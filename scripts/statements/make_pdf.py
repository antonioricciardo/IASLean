#!/usr/bin/env python3
r"""Make IASLean-statements.pdf, at the root of the package: the seven documents of
docs/statements in one file.

    python scripts\statements\make_pdf.py

The documents are turned into one HTML page and printed to PDF by a Chromium-based browser.
Needed, besides Python 3.7 or later:

    pip install markdown playwright

and Chrome, Chromium or Edge. The browser is looked for in the usual places; set the
environment variable BROWSER to its executable if it is somewhere else. The fonts are the
DejaVu families when they are installed (they have the mathematical symbols the documents
use); otherwise the browser's defaults are used.
"""
import os
import pathlib
import re
import shutil
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
DOCS = ROOT / "docs" / "statements"
PDF = ROOT / "IASLean-statements.pdf"
TITLE = "Infinite Atomized Semilattices in Lean: the statements, compared with the text"

CSS = '''
@page { size: A4; margin: 17mm 15mm 17mm 15mm; }
html { font-family: "DejaVu Serif", serif; font-size: 9.6pt; line-height: 1.42; color: #111; }
body { margin: 0; }
h1 { font-family: "DejaVu Sans", sans-serif; font-size: 17pt; line-height: 1.25;
     margin: 0 0 10pt; break-before: page; }
section:first-of-type h1 { break-before: auto; }
h2 { font-family: "DejaVu Sans", sans-serif; font-size: 12pt; margin: 18pt 0 5pt;
     padding-top: 6pt; border-top: 0.6pt solid #999; break-after: avoid; }
h3 { font-family: "DejaVu Sans", sans-serif; font-size: 10.4pt; margin: 13pt 0 4pt;
     break-after: avoid; }
p { margin: 0 0 6.5pt; orphans: 2; widows: 2; }
ul { margin: 0 0 6.5pt; padding-left: 16pt; } li { margin-bottom: 2.5pt; }
code { font-family: "DejaVu Sans Mono", monospace; font-size: 8.3pt; background: #f1f1ee;
       padding: 0 1.5pt; border-radius: 2pt; overflow-wrap: anywhere; }
pre { background: #f6f6f3; border: 0.5pt solid #d6d6d0; border-radius: 3pt; padding: 6pt 7pt;
      margin: 0 0 8pt; white-space: pre-wrap; overflow-wrap: anywhere; line-height: 1.32; }
pre code { background: none; padding: 0; font-size: 7.7pt; }
table { border-collapse: collapse; width: 100%; margin: 0 0 9pt; font-size: 8.4pt; }
th, td { border: 0.5pt solid #bbb; padding: 2.5pt 4pt; vertical-align: top; text-align: left; }
th { background: #ecece8; font-family: "DejaVu Sans", sans-serif; }
td code { font-size: 7.6pt; }
tr { break-inside: avoid; }
.glance td:nth-child(1), .glance td:nth-child(4), .glance td:nth-child(5) { white-space: nowrap; }
hr { border: 0; border-top: 0.5pt solid #bbb; margin: 12pt 0; }
.comment { color: #5f6b5f; }
'''

FOOTER = ('<div style="font-family:DejaVu Sans,sans-serif;font-size:7pt;color:#666;width:100%;'
          'padding:0 15mm;display:flex;justify-content:space-between;">'
          '<span>Infinite Atomized Semilattices in Lean — the statements, compared with the '
          'text</span>'
          '<span><span class="pageNumber"></span> / <span class="totalPages"></span></span></div>')


def find_browser():
    if os.environ.get("BROWSER"):
        return os.environ["BROWSER"]
    for name in ("google-chrome", "chromium", "chromium-browser", "chrome", "msedge"):
        path = shutil.which(name)
        if path:
            return path
    candidates = [
        r"C:\Program Files\Google\Chrome\Application\chrome.exe",
        r"C:\Program Files (x86)\Google\Chrome\Application\chrome.exe",
        r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe",
        r"C:\Program Files\Microsoft\Edge\Application\msedge.exe",
        "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
        "/Applications/Microsoft Edge.app/Contents/MacOS/Microsoft Edge",
    ]
    for path in candidates:
        if os.path.exists(path):
            return path
    return None


def grey_comments(code):
    """The `-- name · file` lines of the Lean blocks in a quieter colour."""
    return '\n'.join('<span class="comment">%s</span>' % line
                     if line.lstrip().startswith('--') else line
                     for line in code.split('\n'))


def html():
    import markdown
    sections = []
    for path in sorted(DOCS.glob('[0-9]-*.md')):
        h = markdown.markdown(path.read_text(encoding='utf-8'),
                              extensions=['tables', 'fenced_code', 'sane_lists'])
        h = re.sub(r'(<pre><code[^>]*>)(.*?)(</code></pre>)',
                   lambda m: m.group(1) + grey_comments(m.group(2)) + m.group(3), h, flags=re.S)
        h = re.sub(r'<table>(\s*<thead>\s*<tr>\s*<th>item</th>)', r'<table class="glance">\1', h)
        sections.append('<section>\n%s\n</section>' % h)
    return ('<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><title>%s</title>'
            '<style>%s</style></head><body>%s</body></html>'
            % (TITLE, CSS, '\n'.join(sections)))


def main():
    try:
        import markdown  # noqa: F401
        from playwright.sync_api import sync_playwright
    except ImportError as e:
        print('missing Python package (%s): pip install markdown playwright' % e.name)
        return 1
    browser = find_browser()
    if not browser:
        print('no Chrome, Chromium or Edge found: set the environment variable BROWSER')
        return 1
    page_html = DOCS / '_statements.html'
    page_html.write_text(html(), encoding='utf-8')
    try:
        with sync_playwright() as pw:
            b = pw.chromium.launch(executable_path=browser, args=['--no-sandbox'])
            page = b.new_page()
            page.goto(page_html.as_uri())
            page.wait_for_load_state('networkidle')
            options = dict(path=str(PDF), format='A4', print_background=True,
                           display_header_footer=True, header_template='<span></span>',
                           footer_template=FOOTER, prefer_css_page_size=True,
                           margin=dict(top='17mm', bottom='17mm', left='15mm', right='15mm'))
            try:
                page.pdf(outline=True, tagged=True, **options)
            except TypeError:       # an older playwright: no outline option
                page.pdf(**options)
            b.close()
    finally:
        page_html.unlink()
    print('wrote %s (%.1f MB)' % (PDF.name, PDF.stat().st_size / 1e6))
    return 0


if __name__ == '__main__':
    sys.exit(main())
