#!/bin/sh
# Build the corrected copy of the paper, paper/metric-tsp-corrected.pdf.
#
# The paper is by A. R. Karlin, N. Klein and S. Oveis Gharan. Its arXiv license lets only arXiv
# distribute it, so this repository does not contain it. This script downloads its LaTeX source
# from arXiv (version 6), applies the corrections in corrections.patch with apply_patch.py, and runs
# pdflatex and bibtex. It reports errors, undefined references and multiply defined labels. It needs
# curl, tar, python3, pdflatex and bibtex. It writes the PDF here and everything else to build/.
cd "$(dirname "$0")" || exit 1
mkdir -p build
tarball=build/arXiv-2007.01409v6.tar.gz
expected=96d65578d82dbf0c5fb1867495776a2122f99fd43667431620bacd4eafd1d6f0
if [ ! -f "$tarball" ]; then
  curl -fsSL -o "$tarball.part" https://arxiv.org/src/2007.01409v6 \
    || { echo "the download from arXiv failed"; exit 1; }
  mv "$tarball.part" "$tarball"
fi
actual=$(python3 -c 'import hashlib, sys; print(hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest())' "$tarball")
[ "$actual" = "$expected" ] || { echo "$tarball is not the source of arXiv:2007.01409v6"; exit 1; }
rm -rf build/src && mkdir build/src
tar -xzf "$tarball" -C build/src || exit 1
python3 apply_patch.py corrections.patch build/src > build/patch.txt || exit 1

cd build/src || exit 1
run() { pdflatex -interaction=nonstopmode -halt-on-error paper.tex > stdout.txt 2>&1; }
run || { echo "pdflatex failed, see build/src/paper.log"; exit 1; }
bibtex paper > bibtex.txt 2>&1
run && run || { echo "pdflatex failed, see build/src/paper.log"; exit 1; }
ok=1
if grep -n '^!' paper.log; then ok=0; fi
if grep -n -E 'Reference .* undefined|There were undefined references|Citation .* undefined' paper.log; then ok=0; fi
if grep -n -E 'multiply defined' paper.log; then ok=0; fi
if grep -n 'FIXKIND MISSING' paper.log; then ok=0; fi
[ -f paper.pdf ] || ok=0
if [ $ok -eq 0 ]; then echo "errors, see build/src/paper.log"; exit 1; fi
cp paper.pdf ../../metric-tsp-corrected.pdf
cd ../.. || exit 1
echo "metric-tsp-corrected.pdf: $(pdfinfo metric-tsp-corrected.pdf 2>/dev/null | sed -n 's/^Pages: *//p') pages"
