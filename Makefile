# SPINELEAN_HOME: spinelean の checkout（Lake の依存と同じコミット。bin/spinelean を使う）。CRUBY・SPINEL も要る
SPINELEAN_HOME ?= ../spinelean

.PHONY: verify
verify:
	$(CRUBY) $(SPINELEAN_HOME)/bin/spinelean verify
