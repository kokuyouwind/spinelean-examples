# spinelean は gem で入れる（Gemfile）。版は lakefile.toml の rev とそろえる。CRUBY・SPINEL も要る
SPINELEAN ?= bundle exec spinelean

.PHONY: verify
verify:
	$(SPINELEAN) verify

# 差分のある対象だけ（既定は origin/main から）
BASE ?= origin/main

.PHONY: verify-changed
verify-changed:
	$(SPINELEAN) verify --since $(BASE)
