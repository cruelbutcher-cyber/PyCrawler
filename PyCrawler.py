import webview
import threading
import json
import os
import sys
import requests
from bs4 import BeautifulSoup, FeatureNotFound
from urllib.parse import urljoin, urlparse, parse_qs, unquote, quote, urlunparse
from collections import deque
import csv
import datetime
import re
import time
from io import StringIO
import hashlib
import html
import logging
import tldextract
from urllib3.util import Retry
from requests.adapters import HTTPAdapter

# Optimization: Disable WebKitGTK hardware acceleration on Linux to prevent system hangs/freezes.
if sys.platform.startswith('linux'):
    os.environ['WEBKIT_DISABLE_COMPOSITING_MODE'] = '1'
    os.environ['WEBKIT_FORCE_SANDBOX'] = '0'

# =========================================================================
# 1. CRAWLER CORE ENGINE (From crawler_core.py)
# =========================================================================

class EnhancedWebCrawler:
    def __init__(self, start_url, crawl_mode="Standard", keywords=None, status_callback=None, progress_callback=None, result_callback=None):
        self.session = self._create_session()
        self.start_url = start_url
        self.keywords = keywords if keywords else ["gowithguide", "go with guide", "go-with-guide"]
        self.main_domain = urlparse(start_url).netloc
        self.crawl_mode = crawl_mode
        self.max_pages = {"Quick": 5, "Standard": 150, "Complete": 5000}[crawl_mode]
        self.visited = set()
        self.results = []
        self.queue = deque([start_url])
        self.categories = []
        self.current_category = None
        self.status_messages = []
        self.user_stopped = False
        self.pages_crawled = 0
        self.redirect_cache = {}
        self.internal_links = set()
        self.known_shorteners = [
            'bit.ly', 'tinyurl.com', 'goo.gl', 't.co', 'ow.ly', 'is.gd',
            'buff.ly', 'adf.ly', 'bit.do', 'mcaf.ee', 'su.pr', 'tiny.cc',
            'tidd.ly', 'redirectingat.com', 'go.redirectingat.com', 'go.skimresources.com'
        ]
        self.awin_domains = ['awin1.com', 'zenaps.com']
        self.potential_affiliate_domains = [
            'track.', 'go.', 'click.', 'buy.', 'shop.', 'link.', 'visit.',
            'affiliate.', 'partners.', 'tracking.', 'redirect.', 'ref.'
        ]
        self.potential_affiliate_paths = [
            '/visit', '/go', '/goto', '/redirect', '/click', '/buy', '/shop',
            '/link', '/affiliate', '/partner', '/tracking', '/ref', '/out'
        ]
        self.potential_affiliate_params = [
            'site', 'url', 'link', 'goto', 'target', 'redirect', 'redirect_to',
            'dest', 'destination', 'u', 'to', 'out', 'away', 'href'
        ]
        self.url_fragments_checked = set()
        self.status_callback = status_callback
        self.progress_callback = progress_callback
        self.result_callback = result_callback
        self.setup_logger()

    def setup_logger(self):
        self.logger = logging.getLogger('crawler')
        self.logger.setLevel(logging.INFO)
        if not self.logger.handlers:
            handler = logging.StreamHandler()
            formatter = logging.Formatter('%(asctime)s - %(levelname)s - %(message)s')
            handler.setFormatter(formatter)
            self.logger.addHandler(handler)

    def _create_session(self):
        session = requests.Session()
        retries = Retry(
            total=3,
            backoff_factor=0.5,
            status_forcelist=[429, 500, 502, 503, 504],
            allowed_methods=["GET", "HEAD"]
        )
        adapter = HTTPAdapter(max_retries=retries)
        session.mount("http://", adapter)
        session.mount("https://", adapter)
        session.headers.update({
            'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/91.0.4472.124 Safari/537.36',
            'Accept': 'text/html,application/xhtml+xml,application/xml;q=0.9,image/webp,*/*;q=0.8',
            'Accept-Language': 'en-US,en;q=0.5',
            'Connection': 'keep-alive',
            'Upgrade-Insecure-Requests': '1',
            'Cache-Control': 'max-age=0'
        })
        return session

    def get_soup(self, html_content):
        try:
            return BeautifulSoup(html_content, 'lxml')
        except FeatureNotFound:
            return BeautifulSoup(html_content, 'html.parser')

    def is_same_domain(self, url):
        main_domain_parts = tldextract.extract(self.start_url)
        url_domain_parts = tldextract.extract(url)
        return (main_domain_parts.domain == url_domain_parts.domain and
                main_domain_parts.suffix == url_domain_parts.suffix)

    def is_subdomain_of(self, url_netloc):
        main_domain = self.main_domain.replace("www.", "").lower()
        url_netloc = url_netloc.replace("www.", "").lower()
        return url_netloc.endswith("." + main_domain) or url_netloc == main_domain

    def is_relevant_path(self, url):
        parsed_url = urlparse(url)
        path = parsed_url.path.lower()
        if re.search(r'\.(jpg|jpeg|png|gif|svg|pdf|zip|rar|css|js|xml|json)$', path):
            return False
        if re.search(r'/(login|logout|register|signin|signout|cart|checkout|privacy|terms)/?$', path):
            return False
        if re.search(r'/(post|article|blog|news|story|travel|guide|destination|affiliate)/', path):
            return True
        if len(parse_qs(parsed_url.query)) > 3:
            return False
        return True

    def normalize_url(self, url):
        parsed = urlparse(url)
        normalized = urlunparse((parsed.scheme, parsed.netloc, parsed.path,
                                parsed.params, parsed.query, ''))
        if normalized.endswith('/'):
            normalized = normalized[:-1]
        return normalized

    def looks_like_affiliate_url(self, url):
        url_lower = url.lower()
        parsed_url = urlparse(url_lower)
        netloc = parsed_url.netloc
        path = parsed_url.path

        if any(shortener in netloc for shortener in self.known_shorteners):
            return True
        if any(tracker in netloc for tracker in self.potential_affiliate_domains):
            return True
        if any(domain in netloc for domain in self.awin_domains):
            query_params = parse_qs(parsed_url.query)
            if 'v' in query_params and query_params['v'][0] == '87121':
                return True
            if 'awinmid' in query_params and query_params['awinmid'][0] == '87121':
                return True
        if any(aff_path in path for aff_path in self.potential_affiliate_paths):
            return True
        query_params = parse_qs(parsed_url.query)
        affiliate_params = ['aff', 'affid', 'affiliateid', 'ref', 'refid', 'referral',
                           'referralid', 'partner', 'partnerId', 'utm_source']
        for param in affiliate_params:
            if param in query_params:
                return True
        for param in self.potential_affiliate_params:
            if param in query_params:
                param_value = query_params[param][0].lower()
                if any(keyword in param_value for keyword in self.keywords):
                    return True
        tracking_params = ['utm_', 'ref', 'aff', 'source', 'campaign', 'medium']
        tracking_count = sum(1 for param in query_params if any(t in param for t in tracking_params))
        if tracking_count >= 2:
            return True
        if 'awc' in query_params:
            awc_value = query_params['awc'][0]
            if '87121' in awc_value:
                return True
        return False

    def extract_redirection_url(self, html_content, url):
        soup = self.get_soup(html_content)
        redirect_urls = []
        meta_refresh = soup.find('meta', attrs={'http-equiv': re.compile('^refresh$', re.I)})
        if meta_refresh and meta_refresh.get('content'):
            match = re.search(r'url=(.+)', meta_refresh['content'], re.I)
            if match:
                redirect_url = match.group(1).strip()
                redirect_urls.append(urljoin(url, redirect_url))
        script_patterns = [
            r'window\.location(?:\.href)?\s*=\s*[\'"](.+?)[\'"]',
            r'window\.location\.replace\([\'"](.+?)[\'"]\)',
            r'window\.open\([\'"](.+?)[\'"]\)',
            r'location\.href\s*=\s*[\'"](.+?)[\'"]',
            r'location\.replace\([\'"](.+?)[\'"]\)',
            r'setTimeout\([\'"]window\.location\.href=[\'"](.+?)[\'"][\'"]',
            r'url:\s*[\'"](.+?)[\'"]',
            r'href=[\'"](.+?)[\'"]'
        ]
        scripts = soup.find_all('script')
        for script in scripts:
            if script.string:
                for pattern in script_patterns:
                    matches = re.findall(pattern, script.string)
                    for match in matches:
                        if len(match) > 10:
                            redirect_urls.append(urljoin(url, match))
        parsed_url = urlparse(url)
        query_params = parse_qs(parsed_url.query)
        redirect_params = ['redirect_to', 'redirect', 'url', 'link', 'goto', 'target', 'ued']
        for param in redirect_params:
            if param in query_params:
                decoded_url = unquote(query_params[param][0])
                redirect_urls.append(urljoin(url, decoded_url))
        return redirect_urls

    def check_url_for_keywords(self, url, source_url):
        if not url or not isinstance(url, str):
            return
        url_hash = hashlib.md5(url.encode()).hexdigest()
        if url_hash in self.url_fragments_checked:
            return
        self.url_fragments_checked.add(url_hash)
        matched_kws = self.get_matched_keywords(url)
        if matched_kws:
            self.add_result(
                source_url=source_url,
                matched_url=url,
                element='url',
                attribute='href',
                content=url,
                keywords=matched_kws,
                location_type='direct_url'
            )
        if self.looks_like_affiliate_url(url):
            final_url, history = self.resolve_redirects(url)
            if final_url != url:
                matched_kws_final = self.get_matched_keywords(final_url)
                if matched_kws_final:
                    self.add_result(
                        source_url=source_url,
                        matched_url=final_url,
                        element='url',
                        attribute='href',
                        content=f"Redirected from: {url} to: {final_url}",
                        keywords=matched_kws_final,
                        location_type='redirected_url'
                    )
            for intermediate_url in history:
                matched_kws_intermediate = self.get_matched_keywords(intermediate_url)
                if matched_kws_intermediate:
                    self.add_result(
                        source_url=source_url,
                        matched_url=intermediate_url,
                        element='url',
                        attribute='href',
                        content=f"Redirect chain URL: {intermediate_url}",
                        keywords=matched_kws_intermediate,
                        location_type='redirect_chain_url'
                    )

    def get_matched_keywords(self, text):
        if not text or not isinstance(text, str):
            return []
        matched = []
        text_lower = text.lower()
        for keyword in self.keywords:
            if keyword.lower() in text_lower:
                matched.append(keyword)
        return matched

    def add_result(self, source_url, matched_url, element, attribute, content, keywords, location_type):
        result = {
            'source_url': source_url,
            'matched_url': matched_url,
            'keyword': ', '.join(keywords),
            'location_type': location_type,
            'element': element,
            'attribute': attribute,
            'content': content,
            'timestamp': datetime.datetime.now().strftime('%Y-%m-%d %H:%M:%S')
        }
        self.results.append(result)
        if self.result_callback:
            self.result_callback(result)
        if self.status_callback:
            self.status_callback(f"Found match: {matched_url} (Keyword: {result['keyword']})")

    def resolve_redirects(self, url):
        if url in self.redirect_cache:
            return self.redirect_cache[url]
        history = []
        final_url = url
        try:
            response = self.session.head(url, allow_redirects=True, timeout=5)
            if response.history:
                history = [resp.url for resp in response.history]
                final_url = response.url
            self.redirect_cache[url] = (final_url, history)
        except requests.RequestException:
            self.redirect_cache[url] = (url, [])
        return self.redirect_cache[url]

    def process_url(self, url):
        if url in self.visited or self.pages_crawled >= self.max_pages or not url or self.user_stopped:
            return []
        self.visited.add(url)
        self.pages_crawled += 1
        if self.progress_callback:
            self.progress_callback(self.pages_crawled / self.max_pages)
        try:
            response = self.session.get(
                url,
                headers={
                    'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36',
                    'Accept': 'text/html,application/xhtml+xml,application/xml'
                },
                timeout=20,
                allow_redirects=True
            )
            response.raise_for_status()
            content_type = response.headers.get('content-type', '').lower()
            if 'text/html' not in content_type:
                return []
            html_content = response.text
            soup = self.get_soup(html_content)
            matched_kws = self.get_matched_keywords(html_content)
            if matched_kws:
                self.add_result(
                    source_url=url,
                    matched_url=url,
                    element='page_content',
                    attribute='text',
                    content=html_content[:200],
                    keywords=matched_kws,
                    location_type='content'
                )
            redirect_urls = self.extract_redirection_url(html_content, url)
            for redirect_url in redirect_urls:
                self.check_url_for_keywords(redirect_url, url)
            links = []
            for a_tag in soup.find_all('a', href=True):
                href = a_tag.get('href')
                if not href:
                    continue
                absolute_url = urljoin(url, href)
                absolute_url = self.normalize_url(absolute_url)
                if (self.is_same_domain(absolute_url) or self.is_subdomain_of(urlparse(absolute_url).netloc)) and self.is_relevant_path(absolute_url):
                    links.append(absolute_url)
                    self.internal_links.add(absolute_url)
                self.check_url_for_keywords(absolute_url, url)
            return links
        except requests.RequestException as e:
            status_code = e.response.status_code if (e.response is not None) else None
            error_message = self.get_user_friendly_error(status_code, url)
            self.logger.warning(error_message)
            if self.status_callback:
                self.status_callback(error_message)
            return []

    def get_user_friendly_error(self, status_code, url):
        error_messages = {
            400: "Bad Request",
            401: "Unauthorized",
            403: "Forbidden",
            404: "URL not found",
            500: "Internal Server Error",
            502: "Bad Gateway",
            503: "Service Unavailable",
            504: "Gateway Timeout",
        }
        if status_code is None:
            message = "Connection error"
        else:
            message = error_messages.get(status_code, f"HTTP {status_code}")
        return f"{message} for URL: {url}"

    def start_crawling(self):
        self.reset_state()
        if self.status_callback:
            self.status_callback(f"Starting crawl of {self.start_url} in {self.crawl_mode} mode")
        while self.queue and not self.user_stopped and self.pages_crawled < self.max_pages:
            url = self.queue.popleft()
            new_urls = self.process_url(url)
            for new_url in new_urls:
                if (new_url not in self.visited and new_url not in self.queue and
                        self.pages_crawled < self.max_pages):
                    self.queue.append(new_url)
            if self.progress_callback:
                self.progress_callback(min(self.pages_crawled / self.max_pages, 1.0))
            if self.results:
                if self.status_callback:
                    self.status_callback(f"Found {len(self.results)} matches")
        if self.status_callback:
            self.status_callback("Crawling completed")
        return self.results

    def reset_state(self):
        self.visited = set()
        self.queue = deque([self.start_url])
        self.results = []
        self.pages_crawled = 0
        self.redirect_cache = {}
        self.internal_links = set()
        self.url_fragments_checked = set()


# =========================================================================
# 2. WEB SEARCH ENGINE fallbacks (From crawler_core.py)
# =========================================================================

def _ddg_search_via_library(query, max_results=30):
    results = []
    ddgs_module = None
    for pkg in ('ddgs', 'duckduckgo_search'):
        try:
            mod = __import__(pkg, fromlist=['DDGS'])
            ddgs_module = getattr(mod, 'DDGS')
            break
        except (ImportError, AttributeError):
            continue
    if ddgs_module is None:
        raise ImportError("Neither 'ddgs' nor 'duckduckgo_search' library is installed.")
    with ddgs_module() as ddgs:
        for r in ddgs.text(query, max_results=max_results):
            results.append({
                'title':   r.get('title', ''),
                'url':     r.get('href', r.get('url', '')),
                'snippet': r.get('body', r.get('snippet', ''))
            })
    return results

def _ddg_search_via_html(query, max_results=30):
    results = []
    session = requests.Session()
    session.headers.update({
        'User-Agent': (
            'Mozilla/5.0 (Windows NT 10.0; Win64; x64) '
            'AppleWebKit/537.36 (KHTML, like Gecko) '
            'Chrome/124.0.0.0 Safari/537.36'
        ),
        'Accept-Language': 'en-US,en;q=0.9',
        'Accept': 'text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8',
        'Referer': 'https://html.duckduckgo.com/',
    })
    ddg_url = 'https://html.duckduckgo.com/html/'
    params = {'q': query, 'kl': 'us-en'}
    try:
        response = session.get(ddg_url, params=params, timeout=15)
        response.raise_for_status()
    except requests.RequestException as exc:
        raise RuntimeError(f"DuckDuckGo HTML request failed: {exc}")
    try:
        soup = BeautifulSoup(response.text, 'lxml')
    except FeatureNotFound:
        soup = BeautifulSoup(response.text, 'html.parser')
    items = soup.select('#links .result')
    for item in items:
        if len(results) >= max_results:
            break
        title_tag = item.select_one('.result__a')
        if not title_tag:
            continue
        title = title_tag.get_text(strip=True)
        raw_href = title_tag.get('href', '')
        if raw_href.startswith('//'):
            raw_href = 'https:' + raw_href
        parsed_href = urlparse(raw_href)
        qs = parse_qs(parsed_href.query)
        if 'uddg' in qs:
            real_url = unquote(qs['uddg'][0])
        else:
            real_url = raw_href
        snippet_tag = item.select_one('.result__snippet')
        snippet = snippet_tag.get_text(strip=True) if snippet_tag else ''
        if real_url and real_url.startswith('http'):
            results.append({'title': title, 'url': real_url, 'snippet': snippet})
    return results

def _ddg_search_via_lite(query, max_results=30):
    import random
    results = []
    session = requests.Session()
    USER_AGENTS = [
        'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36',
        'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/16.6 Safari/605.1.15',
        'Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36',
    ]
    session.headers.update({
        'User-Agent': random.choice(USER_AGENTS),
        'Accept-Language': 'en-US,en;q=0.9',
        'Accept': 'text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8',
    })
    url = 'https://lite.duckduckgo.com/lite/'
    params = {'q': query}
    try:
        response = session.get(url, params=params, timeout=12)
        response.raise_for_status()
    except requests.RequestException as exc:
        raise RuntimeError(f"DuckDuckGo Lite request failed: {exc}")
    soup = BeautifulSoup(response.text, 'html.parser')
    for div in soup.select('div.result'):
        if len(results) >= max_results:
            break
        a_tag = div.select_one('a.result-link')
        if not a_tag:
            continue
        title = a_tag.get_text(strip=True)
        raw_href = a_tag.get('href', '')
        if raw_href.startswith('//'):
            raw_href = 'https:' + raw_href
        results.append({'title': title, 'url': raw_href, 'snippet': ''})
    return results

def _post_filter_results(results, domain, keywords):
    if not domain or not keywords:
        return results
    bare_domain = domain.lower()
    if bare_domain.startswith('www.'):
        bare_domain = bare_domain[4:]
    kw_lower = [kw.lower() for kw in keywords]
    filtered = []
    for r in results:
        url     = r.get('url', '')
        title   = r.get('title', '')
        snippet = r.get('snippet', '')
        try:
            result_netloc = urlparse(url).netloc.lower()
            if result_netloc.startswith('www.'):
                result_netloc = result_netloc[4:]
        except Exception:
            continue
        if result_netloc != bare_domain and not result_netloc.endswith('.' + bare_domain):
            continue
        haystack = (url + ' ' + title + ' ' + snippet).lower()
        if not any(kw in haystack for kw in kw_lower):
            continue
        filtered.append(r)
    return filtered

def ddg_find_urls(query, domain='', keywords=None, max_results=20):
    if keywords is None:
        keywords = []
    fetch_count = max(max_results * 4, 60)
    raw_results = []
    method = 'none'
    ddg_error = ''

    # 1. Try DuckDuckGo Library
    try:
        raw_results = _ddg_search_via_library(query, max_results=fetch_count)
        if raw_results:
            method = 'library'
    except Exception as e:
        ddg_error = f"Library: {e}"

    # 2. Try DuckDuckGo HTML Scrape
    if not raw_results:
        try:
            raw_results = _ddg_search_via_html(query, max_results=fetch_count)
            if raw_results:
                method = 'html_scrape'
        except Exception as html_err:
            ddg_error += f" | HTML: {html_err}"

    # 3. Try DuckDuckGo Lite Scrape
    if not raw_results:
        try:
            raw_results = _ddg_search_via_lite(query, max_results=fetch_count)
            if raw_results:
                method = 'lite_scrape'
        except Exception as lite_err:
            ddg_error += f" | Lite: {lite_err}"

    filtered = _post_filter_results(raw_results, domain, keywords)
    
    # If we got raw results but post-filtering matched nothing
    if raw_results and not filtered:
        return raw_results, method, 'NO_KEYWORD_DOMAIN_MATCH'
        
    # If we have results, return them cleanly
    if filtered:
        return filtered, method, ''

    # If we got absolutely no results and there was some exception error accumulated
    if ddg_error:
        combined_error = f"DDG search failed ({ddg_error})"
        return [], 'none', combined_error

    # If no errors happened but we simply found 0 results, return empty cleanly!
    return [], 'none', ''




# =========================================================================
# 3. WEBVIEW API BACKEND BRIDGE
# =========================================================================

class Api:
    def __init__(self):
        self.window = None
        self.crawler = None
        self.crawling_thread = None
        self.search_thread = None
        self.crawler_results_cache = []
        self.search_results_cache = []

    def set_window(self, window):
        self.window = window

    def update_status(self, message):
        if self.window:
            escaped_message = json.dumps(message)
            self.window.evaluate_js(f"window.updateStatus({escaped_message})")

    def update_progress(self, value):
        if self.window:
            self.window.evaluate_js(f"window.updateProgress({value})")

    def add_crawl_result(self, result):
        if self.window:
            self.window.evaluate_js(f"window.addCrawlResult({json.dumps(result)})")

    def finish_crawl(self, total_matches):
        if self.window:
            self.window.evaluate_js(f"window.finishCrawl({total_matches})")

    def finish_search(self, results, error, is_warning):
        if self.window:
            self.window.evaluate_js(f"window.finishSearch({json.dumps(results)}, {json.dumps(error)}, {'true' if is_warning else 'false'})")

    def start_crawl(self, url, keyword, mode):
        self.stop_crawl()

        if keyword == "Custom":
            keywords = ["gowithguide"]
        else:
            keywords = [k.strip() for k in keyword.split(",")]

        # Configure and run the local crawler
        self.crawler = EnhancedWebCrawler(
            start_url=url,
            crawl_mode=mode,
            keywords=keywords,
            status_callback=self.update_status,
            progress_callback=self.update_progress,
            result_callback=self.add_crawl_result
        )

        def crawler_task():
            results = []
            try:
                results = self.crawler.start_crawling()
            except Exception as e:
                self.update_status(f"Error: {str(e)}")
            
            self.finish_crawl(len(results))
            self.crawler_results_cache = results

        self.crawling_thread = threading.Thread(target=crawler_task, daemon=True)
        self.crawling_thread.start()

        # Start automated Web Search automatically alongside the crawler!
        def search_task():
            domain = ""
            try:
                parsed = urlparse(url if url.startswith(("http://", "https://")) else "https://" + url)
                domain = parsed.netloc
            except:
                pass
            
            if not domain:
                self.finish_search([], "Could not determine domain from URL.", False)
                return

            query = f'site:{domain} "{keywords[0] if keywords else ""}"'
            
            try:
                if self.window:
                    self.window.evaluate_js("window.startSearchUI()")
                
                results, method, error = ddg_find_urls(query, domain=domain, keywords=keywords, max_results=20)
                
                is_warning = False
                if error == 'NO_KEYWORD_DOMAIN_MATCH':
                    is_warning = True
                    results = [] # clear raw results if domain/keyword match warning is raised
                
                self.finish_search(results, error if error != 'NO_KEYWORD_DOMAIN_MATCH' else '', is_warning)
                self.search_results_cache = results

            except Exception as e:
                self.finish_search([], str(e), False)

        self.search_thread = threading.Thread(target=search_task, daemon=True)
        self.search_thread.start()

    def stop_crawl(self):
        if self.crawler:
            self.crawler.user_stopped = True
            self.crawler.queue.clear()
            
    def save_crawl_results(self):
        if not self.crawler_results_cache:
            return False
        
        file_types = ('CSV files (*.csv)', 'All files (*.*)')
        if self.window:
            result = self.window.create_file_dialog(
                webview.SAVE_DIALOG, 
                directory='', 
                save_filename=f"crawl_report_{datetime.datetime.now().strftime('%Y%m%d_%H%M%S')}.csv", 
                file_types=file_types
            )
            if result and isinstance(result, tuple) and len(result) > 0:
                file_path = result[0]
                csv_file = StringIO()
                writer = csv.DictWriter(csv_file, fieldnames=['source_url', 'matched_url', 'keyword', 'location_type', 'element', 'attribute', 'content_sample', 'timestamp'])
                writer.writeheader()
                for r in self.crawler_results_cache:
                    writer.writerow({
                        'source_url': r['source_url'],
                        'matched_url': r['matched_url'],
                        'keyword': r['keyword'],
                        'location_type': r['location_type'],
                        'element': r['element'],
                        'attribute': r['attribute'],
                        'content_sample': r['content'][:300] if r['content'] else '',
                        'timestamp': r['timestamp']
                    })
                with open(file_path, 'w', newline='', encoding='utf-8') as f:
                    f.write(csv_file.getvalue())
                return True
        return False

    def save_search_results(self):
        if not self.search_results_cache:
            return False
            
        file_types = ('CSV files (*.csv)', 'All files (*.*)')
        if self.window:
            result = self.window.create_file_dialog(
                webview.SAVE_DIALOG, 
                directory='', 
                save_filename=f"websearch_results_{datetime.datetime.now().strftime('%Y%m%d_%H%M%S')}.csv", 
                file_types=file_types
            )
            if result and isinstance(result, tuple) and len(result) > 0:
                file_path = result[0]
                with open(file_path, 'w', newline='', encoding='utf-8') as f:
                    writer = csv.DictWriter(f, fieldnames=['title', 'url', 'snippet'])
                    writer.writeheader()
                    for item in self.search_results_cache:
                        writer.writerow({
                            'title': item.get('title', ''),
                            'url': item.get('url', ''),
                            'snippet': item.get('snippet', '')
                        })
                return True
        return False


# =========================================================================
# 4. MODERN GLASSMORPHIC HTML INTERFACE
# =========================================================================

HTML_CONTENT = """<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>PyCrawler - Ultimate Web Crawler & Searcher</title>
    <link href="https://fonts.googleapis.com/css2?family=Outfit:wght@300;400;500;600;700;800&family=JetBrains+Mono:wght@400;500;600&display=swap" rel="stylesheet">
    <style>
        :root {
            --bg-base: #060913;
            --bg-surface: rgba(13, 20, 38, 0.6);
            --bg-card-hover: rgba(22, 32, 60, 0.7);
            --border-glow: rgba(99, 102, 241, 0.15);
            --border-glow-focus: rgba(99, 102, 241, 0.4);
            --text-primary: #f8fafc;
            --text-secondary: #94a3b8;
            --accent: #6366f1;
            --accent-glow: rgba(99, 102, 241, 0.35);
            --accent-hover: #4f46e5;
            --danger: #f43f5e;
            --danger-glow: rgba(244, 63, 94, 0.35);
            --success: #10b981;
            --success-glow: rgba(16, 185, 129, 0.35);
            --warning: #fbbf24;
            --warning-glow: rgba(251, 191, 36, 0.35);
            --font-main: 'Outfit', sans-serif;
            --font-mono: 'JetBrains Mono', monospace;
            color-scheme: dark;
        }

        * {
            box-sizing: border-box;
            margin: 0;
            padding: 0;
        }

        body {
            font-family: var(--font-main);
            background-color: var(--bg-base);
            background-image: 
                radial-gradient(circle at 10% 10%, rgba(99, 102, 241, 0.12) 0%, transparent 40%),
                radial-gradient(circle at 90% 80%, rgba(16, 185, 129, 0.08) 0%, transparent 40%);
            color: var(--text-primary);
            height: 100vh;
            overflow: hidden;
            display: flex;
            justify-content: center;
            align-items: center;
        }

        .app-container {
            width: 100%;
            height: 100%;
            padding: 24px;
            display: flex;
            flex-direction: column;
            gap: 20px;
        }

        header.app-header {
            display: flex;
            justify-content: space-between;
            align-items: center;
            border-bottom: 1px solid rgba(255, 255, 255, 0.06);
            padding-bottom: 16px;
        }

        .header-title-container {
            display: flex;
            align-items: center;
            gap: 12px;
        }

        .logo-icon {
            width: 36px;
            height: 36px;
            background: linear-gradient(135deg, var(--accent) 0%, var(--success) 100%);
            border-radius: 10px;
            display: flex;
            align-items: center;
            justify-content: center;
            font-weight: 800;
            font-size: 20px;
            box-shadow: 0 0 16px var(--accent-glow);
        }

        .app-header h1 {
            font-size: 24px;
            font-weight: 800;
            letter-spacing: -0.5px;
            background: linear-gradient(to right, #ffffff, var(--text-secondary));
            -webkit-background-clip: text;
            -webkit-text-fill-color: transparent;
        }

        .tabs {
            display: flex;
            gap: 8px;
            background: rgba(255, 255, 255, 0.03);
            padding: 4px;
            border-radius: 12px;
            border: 1px solid rgba(255, 255, 255, 0.05);
            align-self: flex-start;
        }

        .tab-btn {
            background: transparent;
            border: none;
            color: var(--text-secondary);
            padding: 10px 20px;
            font-size: 15px;
            font-weight: 600;
            font-family: var(--font-main);
            border-radius: 8px;
            cursor: pointer;
            transition: all 0.25s cubic-bezier(0.4, 0, 0.2, 1);
            display: flex;
            align-items: center;
            gap: 8px;
            position: relative;
        }

        .tab-btn.active {
            color: #ffffff;
            background: rgba(255, 255, 255, 0.08);
            box-shadow: inset 0 1px 0 rgba(255, 255, 255, 0.1);
        }

        .tab-btn:hover:not(.active) {
            color: #ffffff;
            background: rgba(255, 255, 255, 0.03);
        }

        .badge {
            display: inline-flex;
            align-items: center;
            justify-content: center;
            min-width: 20px;
            height: 20px;
            border-radius: 10px;
            padding: 0 6px;
            font-size: 11px;
            font-weight: 800;
            transition: all 0.3s ease;
            animation: badgePulse 2s infinite ease-in-out;
        }

        @keyframes badgePulse {
            0% { transform: scale(1); }
            50% { transform: scale(1.08); }
            100% { transform: scale(1); }
        }

        .badge.hidden {
            display: none;
        }

        .badge.success {
            background: linear-gradient(135deg, var(--success) 0%, #059669 100%);
            color: #ffffff;
            box-shadow: 0 0 12px var(--success-glow);
        }

        .badge.danger {
            background: linear-gradient(135deg, var(--danger) 0%, #be123c 100%);
            color: #ffffff;
            box-shadow: 0 0 12px var(--danger-glow);
        }

        .tab-content {
            display: none;
            flex: 1;
            flex-direction: column;
            overflow: hidden;
            gap: 20px;
        }

        .tab-content.active {
            display: flex;
        }

        .glass {
            background: var(--bg-surface);
            backdrop-filter: blur(16px) saturate(180%);
            -webkit-backdrop-filter: blur(16px) saturate(180%);
            border: 1px solid var(--border-glow);
            border-radius: 16px;
            padding: 24px;
            box-shadow: 0 8px 32px 0 rgba(0, 0, 0, 0.37);
            transition: border-color 0.3s;
        }

        .glass:hover {
            border-color: rgba(99, 102, 241, 0.25);
        }

        .config-grid {
            display: grid;
            grid-template-columns: 2fr 2fr 1fr;
            gap: 16px;
            margin-bottom: 20px;
        }

        .input-group {
            display: flex;
            flex-direction: column;
            gap: 8px;
        }

        label {
            font-size: 13px;
            font-weight: 600;
            color: var(--text-secondary);
            text-transform: uppercase;
            letter-spacing: 0.5px;
        }

        input, select {
            width: 100%;
            padding: 12px 16px;
            border-radius: 10px;
            border: 1px solid var(--border-glow);
            background: rgba(10, 15, 30, 0.8);
            color: var(--text-primary);
            font-family: var(--font-main);
            font-size: 14px;
            transition: all 0.2s cubic-bezier(0.4, 0, 0.2, 1);
            outline: none;
        }

        input:focus, select:focus {
            border-color: var(--accent);
            box-shadow: 0 0 0 3px var(--accent-glow);
            background: rgba(10, 15, 30, 0.95);
        }

        select {
            background-image: url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' fill='none' viewBox='0 0 24 24' stroke='%2394a3b8'%3E%3Cpath stroke-linecap='round' stroke-linejoin='round' stroke-width='2.5' d='M19 9l-7 7-7-7'%3E%3C/path%3E%3C/svg%3E");
            background-repeat: no-repeat;
            background-position: right 14px center;
            background-size: 14px;
            padding-right: 40px;
            appearance: none;
            cursor: pointer;
        }

        .actions {
            display: flex;
            gap: 12px;
        }

        .btn {
            padding: 12px 28px;
            border-radius: 10px;
            border: none;
            font-weight: 700;
            font-size: 14px;
            font-family: var(--font-main);
            cursor: pointer;
            transition: all 0.25s cubic-bezier(0.4, 0, 0.2, 1);
            display: inline-flex;
            align-items: center;
            justify-content: center;
            gap: 8px;
        }

        .btn-primary {
            background: linear-gradient(135deg, var(--accent) 0%, #4f46e5 100%);
            color: white;
            box-shadow: 0 4px 14px var(--accent-glow);
        }

        .btn-primary:hover:not(:disabled) {
            background: linear-gradient(135deg, #4f46e5 0%, #4338ca 100%);
            transform: translateY(-1px);
            box-shadow: 0 6px 20px var(--accent-glow);
        }

        .btn-danger {
            background: linear-gradient(135deg, var(--danger) 0%, #e11d48 100%);
            color: white;
            box-shadow: 0 4px 14px var(--danger-glow);
        }

        .btn-danger:hover:not(:disabled) {
            background: linear-gradient(135deg, #e11d48 0%, #be123c 100%);
            transform: translateY(-1px);
            box-shadow: 0 6px 20px var(--danger-glow);
        }

        .btn-secondary {
            background: rgba(255, 255, 255, 0.05);
            color: var(--text-primary);
            border: 1px solid rgba(255, 255, 255, 0.08);
        }

        .btn-secondary:hover:not(:disabled) {
            background: rgba(255, 255, 255, 0.1);
            border-color: rgba(255, 255, 255, 0.15);
            transform: translateY(-1px);
        }

        .btn:disabled {
            opacity: 0.4;
            cursor: not-allowed;
            transform: none !important;
            box-shadow: none !important;
        }

        .status-panel {
            flex: 1;
            display: flex;
            flex-direction: column;
            overflow: hidden;
            gap: 16px;
        }

        .status-header {
            display: flex;
            justify-content: space-between;
            align-items: center;
        }

        .status-badge-container {
            display: flex;
            align-items: center;
            gap: 10px;
        }

        .status-pill {
            padding: 6px 12px;
            border-radius: 20px;
            font-size: 12px;
            font-weight: 700;
            text-transform: uppercase;
            letter-spacing: 0.5px;
            background: rgba(255, 255, 255, 0.05);
            border: 1px solid rgba(255, 255, 255, 0.08);
            color: var(--text-secondary);
        }

        .status-pill.running {
            background: rgba(99, 102, 241, 0.1);
            border-color: rgba(99, 102, 241, 0.2);
            color: #818cf8;
        }

        .status-pill.completed {
            background: rgba(16, 185, 129, 0.1);
            border-color: rgba(16, 185, 129, 0.2);
            color: #34d399;
        }

        .status-pill.stopped {
            background: rgba(244, 63, 94, 0.1);
            border-color: rgba(244, 63, 94, 0.2);
            color: #fb7185;
        }

        .matches-pill {
            font-size: 13px;
            font-weight: 600;
            color: var(--text-primary);
            background: rgba(255, 255, 255, 0.04);
            padding: 6px 14px;
            border-radius: 8px;
            border: 1px solid rgba(255, 255, 255, 0.06);
        }

        .progress-container {
            width: 100%;
            height: 8px;
            background: rgba(255, 255, 255, 0.03);
            border-radius: 4px;
            overflow: hidden;
            border: 1px solid rgba(255, 255, 255, 0.05);
        }

        .progress-bar {
            height: 100%;
            width: 0%;
            background: linear-gradient(90deg, var(--accent) 0%, var(--success) 100%);
            box-shadow: 0 0 10px var(--accent-glow);
            border-radius: 4px;
            transition: width 0.3s cubic-bezier(0.4, 0, 0.2, 1);
        }

        .log-container {
            flex: 1;
            overflow-y: auto;
            font-family: var(--font-mono);
            font-size: 13px;
            background: rgba(5, 7, 15, 0.95);
            border-radius: 12px;
            padding: 16px;
            border: 1px solid var(--border-glow);
            display: flex;
            flex-direction: column;
            gap: 8px;
            scroll-behavior: smooth;
        }

        /* Customize Scrollbars */
        ::-webkit-scrollbar {
            width: 8px;
            height: 8px;
        }
        ::-webkit-scrollbar-track {
            background: transparent;
        }
        ::-webkit-scrollbar-thumb {
            background: rgba(255, 255, 255, 0.08);
            border-radius: 4px;
        }
        ::-webkit-scrollbar-thumb:hover {
            background: rgba(255, 255, 255, 0.15);
        }

        .log-entry {
            color: var(--text-secondary);
            line-height: 1.5;
            animation: fadeIn 0.2s ease-out;
            padding-bottom: 4px;
            border-bottom: 1px solid rgba(255, 255, 255, 0.02);
        }

        .log-entry.highlight {
            color: var(--success);
            font-weight: 600;
        }

        .log-entry.error {
            color: var(--danger);
            font-weight: 600;
        }

        /* Results Display */
        .result-card {
            background: rgba(255, 255, 255, 0.02);
            border: 1px solid rgba(255, 255, 255, 0.04);
            border-radius: 12px;
            padding: 16px;
            margin-bottom: 12px;
            transition: all 0.25s ease;
            animation: slideIn 0.3s cubic-bezier(0.4, 0, 0.2, 1);
        }

        .result-card:hover {
            background: rgba(255, 255, 255, 0.04);
            border-color: rgba(99, 102, 241, 0.2);
            transform: translateY(-2px);
            box-shadow: 0 4px 20px rgba(0, 0, 0, 0.2);
        }

        .result-card-header {
            display: flex;
            justify-content: space-between;
            align-items: flex-start;
            gap: 12px;
            margin-bottom: 8px;
        }

        .result-card-title {
            color: #ffffff;
            font-weight: 600;
            font-size: 15px;
        }

        .result-card-badge {
            font-size: 11px;
            font-weight: 700;
            text-transform: uppercase;
            padding: 2px 8px;
            border-radius: 4px;
            background: rgba(99, 102, 241, 0.1);
            color: #818cf8;
            border: 1px solid rgba(99, 102, 241, 0.15);
        }

        .result-card-url {
            color: var(--success);
            font-size: 13px;
            text-decoration: none;
            display: inline-block;
            margin-bottom: 8px;
            word-break: break-all;
            transition: color 0.2s;
        }

        .result-card-url:hover {
            color: #34d399;
            text-decoration: underline;
        }

        .result-card-snippet {
            color: var(--text-secondary);
            font-size: 13px;
            line-height: 1.5;
        }

        /* Search Results layout */
        .info-bar {
            display: flex;
            justify-content: space-between;
            align-items: center;
            background: rgba(255, 255, 255, 0.02);
            padding: 16px 20px;
            border-radius: 12px;
            border: 1px solid rgba(255, 255, 255, 0.04);
            margin-bottom: 16px;
        }

        .search-status-label {
            font-weight: 600;
            font-size: 14px;
        }

        @keyframes fadeIn {
            from { opacity: 0; transform: translateY(4px); }
            to { opacity: 1; transform: translateY(0); }
        }

        @keyframes slideIn {
            from { opacity: 0; transform: translateY(8px); }
            to { opacity: 1; transform: translateY(0); }
        }
    </style>
</head>
<body>
    <div class="app-container">
        <header class="app-header">
            <div class="header-title-container">
                <div class="logo-icon">🕷️</div>
                <h1 style="margin: 0; padding: 0;">PyCrawler</h1>
            </div>
            
            <div class="tabs">
                <button id="tab-btn-crawler" class="tab-btn active" onclick="switchTab('crawler')">
                    🕷️ Web Crawler
                </button>
                <button id="tab-btn-search" class="tab-btn" onclick="switchTab('search')">
                    🔍 Web Search
                    <span id="search-badge" class="badge hidden"></span>
                </button>
            </div>
        </header>

        <!-- Web Crawler Tab -->
        <div class="tab-content active" id="tab-crawler">
            <div class="glass">
                <div class="config-grid">
                    <div class="input-group">
                        <label for="url">Target Website URL</label>
                        <input type="text" id="url" value="https://gowithguide.com" placeholder="e.g. https://example.com">
                    </div>
                    <div class="input-group">
                        <label for="keyword">Keywords (comma separated)</label>
                        <input type="text" id="keyword" value="gowithguide, go with guide, go-with-guide" placeholder="Keywords to search...">
                    </div>
                    <div class="input-group">
                        <label for="mode">Crawl Depth / Mode</label>
                        <select id="mode">
                            <option value="Quick">⚡ Quick (5 pages)</option>
                            <option value="Standard">📋 Standard (150 pages)</option>
                            <option value="Complete" selected>🛡️ Complete (5000 pages)</option>
                        </select>
                    </div>
                </div>
                <div class="actions">
                    <button id="btn-run" class="btn btn-primary" onclick="startCrawl()">
                        ▶️ Run Engine
                    </button>
                    <button id="btn-stop" class="btn btn-danger" onclick="stopCrawl()" disabled>
                        ⏹️ Stop
                    </button>
                    <button id="btn-save-crawler" class="btn btn-secondary" onclick="saveCrawlerResults()" disabled>
                        Export CSV
                    </button>
                </div>
            </div>

            <div class="status-panel glass">
                <div class="status-header">
                    <div class="status-badge-container">
                        <span id="crawler-status" class="status-pill">Idle</span>
                    </div>
                    <span id="crawler-matches" class="matches-pill">Matches found: 0</span>
                </div>
                <div class="progress-container">
                    <div class="progress-bar" id="crawler-progress"></div>
                </div>
                <div class="log-container" id="crawler-log">
                    <div class="log-entry">Engine ready. Enter a URL and click "Run Engine" to start crawling.</div>
                </div>
            </div>
        </div>

        <!-- Web Search Tab -->
        <div class="tab-content" id="tab-search">
            <div class="info-bar glass">
                <div>
                    <span class="text-secondary" style="font-size: 11px; text-transform: uppercase; font-weight: 600; letter-spacing: 0.5px; display: block; margin-bottom: 4px;">Search Status</span>
                    <span id="search-status" class="search-status-label">Waiting for crawler to start...</span>
                </div>
                <button id="btn-save-search" class="btn btn-secondary" onclick="saveSearchResults()" disabled>
                    Export Search CSV
                </button>
            </div>

            <div class="status-panel glass">
                <div class="status-header">
                    <span style="font-weight: 600; color: var(--text-secondary);">DuckDuckGo Results</span>
                    <span id="search-matches" class="matches-pill">Matches found: 0</span>
                </div>
                <div class="log-container" id="search-log" style="font-family: var(--font-main);">
                    <div class="text-secondary" style="text-align: center; padding: 40px; font-size: 15px;">
                        Web Search is fully automated and runs simultaneously when you click "Run Engine".
                    </div>
                </div>
            </div>
        </div>
    </div>

    <script>
        // Polyfill for pywebview if running in external browser
        if (typeof pywebview === 'undefined') {
            window.pywebview = {
                api: {
                    start_crawl: function(url, keyword, mode) { console.log('start_crawl', url, keyword, mode); },
                    stop_crawl: function() { console.log('stop_crawl'); },
                    save_crawl_results: function() { return Promise.resolve(true); },
                    save_search_results: function() { return Promise.resolve(true); }
                }
            };
        }

        function switchTab(tabId) {
            document.querySelectorAll('.tab-btn').forEach(btn => btn.classList.remove('active'));
            document.querySelectorAll('.tab-content').forEach(content => content.classList.remove('active'));
            
            if (tabId === 'crawler') {
                document.getElementById('tab-btn-crawler').classList.add('active');
                document.getElementById('tab-crawler').classList.add('active');
            } else {
                document.getElementById('tab-btn-search').classList.add('active');
                document.getElementById('tab-search').classList.add('active');
            }
        }

        function startCrawl() {
            const url = document.getElementById('url').value.trim();
            const keyword = document.getElementById('keyword').value.trim();
            const mode = document.getElementById('mode').value;

            if (!url) {
                alert("Please enter a target URL.");
                return;
            }

            document.getElementById('btn-run').disabled = true;
            document.getElementById('btn-stop').disabled = false;
            document.getElementById('btn-save-crawler').disabled = true;
            document.getElementById('btn-save-search').disabled = true;
            
            const crawlerStatus = document.getElementById('crawler-status');
            crawlerStatus.innerText = 'Running';
            crawlerStatus.className = 'status-pill running';

            document.getElementById('crawler-log').innerHTML = '<div class="log-entry highlight">Initializing crawling process...</div>';
            document.getElementById('crawler-matches').innerText = 'Matches found: 0';
            document.getElementById('crawler-progress').style.width = '0%';
            
            // Reset search tab UI
            document.getElementById('search-log').innerHTML = '<div class="text-secondary" style="text-align: center; padding: 40px; font-size: 15px;">Search initialized...</div>';
            document.getElementById('search-matches').innerText = 'Matches found: 0';
            document.getElementById('search-status').innerText = 'Starting automated search...';
            
            const badge = document.getElementById('search-badge');
            badge.className = 'badge hidden';
            badge.innerText = '';

            crawlerMatches = 0;

            pywebview.api.start_crawl(url, keyword, mode);
        }

        function stopCrawl() {
            pywebview.api.stop_crawl();
            document.getElementById('btn-run').disabled = false;
            document.getElementById('btn-stop').disabled = true;
            
            const crawlerStatus = document.getElementById('crawler-status');
            crawlerStatus.innerText = 'Stopped';
            crawlerStatus.className = 'status-pill stopped';
            
            const log = document.getElementById('crawler-log');
            log.insertAdjacentHTML('beforeend', `<div class="log-entry error">Crawl stopped by user.</div>`);
            log.scrollTop = log.scrollHeight;
        }

        window.updateStatus = function(msg) {
            const log = document.getElementById('crawler-log');
            let isMatch = msg.includes("Found match:");
            let className = isMatch ? 'log-entry highlight' : 'log-entry';
            
            log.insertAdjacentHTML('beforeend', `<div class="${className}">${msg}</div>`);
            log.scrollTop = log.scrollHeight;
            
            const crawlerStatus = document.getElementById('crawler-status');
            if (crawlerStatus.innerText !== 'Completed' && crawlerStatus.innerText !== 'Stopped') {
                crawlerStatus.innerText = 'Running';
                crawlerStatus.className = 'status-pill running';
            }
        };

        window.updateProgress = function(val) {
            document.getElementById('crawler-progress').style.width = `${val * 100}%`;
        };

        let crawlerMatches = 0;
        window.addCrawlResult = function(res) {
            crawlerMatches++;
            document.getElementById('crawler-matches').innerText = `Matches found: ${crawlerMatches}`;
            const log = document.getElementById('crawler-log');
            log.insertAdjacentHTML('beforeend', `
                <div class="result-card">
                    <div class="result-card-header">
                        <span class="result-card-title">Found Keyword Match</span>
                        <span class="result-card-badge">${res.keyword}</span>
                    </div>
                    <a href="${res.matched_url}" target="_blank" class="result-card-url">${res.matched_url}</a>
                    <div class="result-card-snippet">${res.content ? res.content.substring(0, 150) + '...' : ''}</div>
                </div>
            `);
            log.scrollTop = log.scrollHeight;
        };

        window.finishCrawl = function(total) {
            document.getElementById('btn-run').disabled = false;
            document.getElementById('btn-stop').disabled = true;
            
            const crawlerStatus = document.getElementById('crawler-status');
            crawlerStatus.innerText = 'Completed';
            crawlerStatus.className = 'status-pill completed';
            
            document.getElementById('btn-save-crawler').disabled = (crawlerMatches === 0);
            
            const log = document.getElementById('crawler-log');
            log.insertAdjacentHTML('beforeend', `<div class="log-entry highlight">Crawling completed. Total matches found: ${crawlerMatches}</div>`);
            log.scrollTop = log.scrollHeight;
        };

        window.startSearchUI = function() {
            document.getElementById('search-status').innerText = 'Searching DuckDuckGo...';
        };

        window.finishSearch = function(results, error, isWarning) {
            const badge = document.getElementById('search-badge');
            badge.classList.remove('hidden', 'success', 'danger');
            
            const count = results ? results.length : 0;
            
            if (error || isWarning || count === 0) {
                badge.innerText = 'X';
                badge.classList.add('danger');
                document.getElementById('search-status').innerText = `Completed - 0 result(s)`;
                document.getElementById('search-matches').innerText = `Matches found: 0`;
                
                if (error) {
                    document.getElementById('search-log').innerHTML = `
                        <div class="log-entry error" style="text-align: center; padding: 40px; font-size: 15px;">
                            Error searching: ${error}
                        </div>`;
                } else {
                    document.getElementById('search-log').innerHTML = `
                        <div class="text-secondary" style="text-align: center; padding: 40px; font-size: 15px; font-family: var(--font-main);">
                            No matching search results found.
                        </div>`;
                }
            } else {
                badge.innerText = count.toString();
                badge.classList.add('success');
                document.getElementById('search-status').innerText = `Completed - ${count} result(s)`;
                document.getElementById('search-matches').innerText = `Matches found: ${count}`;
                document.getElementById('btn-save-search').disabled = false;
                
                let html = '';
                results.forEach(r => {
                    html += `
                    <div class="result-card">
                        <div class="result-card-header">
                            <span class="result-card-title">${r.title}</span>
                            <span class="result-card-badge">DDG Result</span>
                        </div>
                        <a href="${r.url}" target="_blank" class="result-card-url">${r.url}</a>
                        <div class="result-card-snippet">${r.snippet}</div>
                    </div>`;
                });
                document.getElementById('search-log').innerHTML = html;
            }
        };

        function saveCrawlerResults() {
            pywebview.api.save_crawl_results().then(res => {
                if (res) console.log("Crawl results exported.");
            });
        }

        function saveSearchResults() {
            pywebview.api.save_search_results().then(res => {
                if (res) console.log("Search results exported.");
            });
        }
    </script>
</body>
</html>
"""


# =========================================================================
# 5. INITIALIZATION & ENTRY POINT
# =========================================================================

def main():
    api = Api()
    
    window = webview.create_window(
        'Enhanced Web Crawler',
        html=HTML_CONTENT,
        js_api=api,
        width=1100,
        height=850,
        resizable=True
    )
    api.set_window(window)
    webview.start(debug=False)

if __name__ == '__main__':
    main()
