#!/usr/bin/env python3
"""png-3.html (the W3C Recommendation, unmodified) to png-3.md, the copy tasks read and cite.

    python3 standard/convert.py        (from projects/libpng; needs pandoc on PATH)

The Recommendation embeds its figures as `<object data="figures/x.svg">`, which pandoc drops:
they become `<img>` first, so the Markdown links the vendored SVGs. Everything else is pandoc's
GitHub Markdown, without raw HTML, wrapped at 100 columns. The result is deterministic for a
given pandoc version (README.md names the one that made png-3.md).
"""

import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main() -> int:
    html = (HERE / "png-3.html").read_text(encoding="utf-8")
    html = re.sub(r'<object\b[^>]*?\bdata="([^"]+)"[^>]*>.*?</object>',
                  lambda m: f'<img src="{m.group(1)}" alt="{m.group(1)}">', html, flags=re.S)
    md = subprocess.run(["pandoc", "-f", "html", "-t", "gfm-raw_html", "--wrap=auto", "--columns=100"],
                        input=html, capture_output=True, text=True, check=True).stdout
    (HERE / "png-3.md").write_text(md, encoding="utf-8")
    sections = len(re.findall(r"^#+ (?:[A-Z]|\d+)(?:\.\d+)*\.? ", md, flags=re.M))
    print(f"png-3.md: {len(md.splitlines())} lines, {sections} numbered sections")
    return 0


if __name__ == "__main__":
    sys.exit(main())
