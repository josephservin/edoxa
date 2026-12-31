The programs behind the measurements of `../lrt-in-edoxa.pdf` (section 8). Build them in a folder of their own, with iRRAM
installed in `$P`, and GMP, MPFR and FLINT in `$B`:

    edoxac ed.edoxa -o ed; edoxac layers.edoxa -o layers; edoxac long_integers.edoxa -o long_integers
    c++ -std=c++11 -O2 -w irram.cc -I$P/include -I$B/include -L$P/lib -L$B/lib -liRRAM -lmpfr -lgmp -Wl,-rpath,$P/lib -o irram
    cc -O2 arb.c -I$B/include -L$B/lib -lflint -lgmp -o arb
    cc -O2 integers_gmp.c -I$B/include -L$B/lib -lgmp -o integers_gmp

`python3 measure.py` prints the times of Edoxa, iRRAM and Arb in milliseconds, then the leading digits. `integers` and
`integers_gmp` time products and quotients. `layers 0 N` and `layers 1 N` run N steps of the logistic map with `lrt` and with `exact`.
