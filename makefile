# Run the tests: make test LISP=/path/to/sbcl
LISP ?= sbcl

.PHONY: test
test:
	cd tests && for t in test-dfa test-search test-set test-utf8-run test-regressions test-swar test-guards; do \
		$(LISP) --script $$t.lisp || exit 1; \
	done
