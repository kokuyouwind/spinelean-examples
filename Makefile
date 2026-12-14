# SPINELEAN_HOME: spinelean の checkout（Lake の依存と同じコミット。bin/spinelean を使う）。CRUBY・SPINEL も要る
SPINELEAN_HOME ?= ../spinelean

.PHONY: verify
verify:
	$(CRUBY) $(SPINELEAN_HOME)/bin/spinelean verify

# 差分のある対象だけ（既定は origin/main から）
BASE ?= origin/main

.PHONY: verify-changed
verify-changed:
	$(CRUBY) $(SPINELEAN_HOME)/bin/spinelean verify --since $(BASE)
