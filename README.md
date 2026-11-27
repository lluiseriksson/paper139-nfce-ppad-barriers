# Paper 139: Transcendental-Free Rational Cauchy–Schwarz Decoding, Inverse-Polynomial Approximate NFCE PPAD-Completeness, Exponential Support-Reweighting Barriers, and Subquadratic-Slack Support Thresholds in Extensive-Form Games

**Author:** Lluis Eriksson (ORCID: 0009-0006-7494-9040)
**Date:** November 27, 2026
**License:** MIT (code & formalization) / CC-BY-4.0 (manuscript)

## Overview

This repository contains the manuscript, constructive Lean 4.36.0 formalization, zero-float exact-rational verifier, adversarial test suite, and publication figures extending Cheval, Horn, Paul, and Shirmohammadi (*Computing Normal-Form Correlated Equilibria in Extensive-Form Games is in PPAD*, `arXiv:2611.34897v1`):

1. **Transcendental-Free Rational Cauchy–Schwarz Decoding:** Proves $\operatorname{TV}(\pi, x\otimes y)^2 \le \frac{1}{4}(\kappa/m^2 - 1)$ purely over $\mathbb{Q}$ (asymptotically tight as $m\to\infty$ on $\kappa/m^2 \in (1, 2)$, $\sqrt{2}\times$ sharper than Pinsker on $(1, 3.51286\dots)$), reducing Theorem 3's gadget $m$ by an exact factor of $8\times$ (and asymptotically reducing $|V|$ by $8\times$ and $\kappa_d$ by $64\times$).
2. **Robust Inverse-Polynomial $\delta$-NFCE $\mathsf{PPAD}$-Completeness:** Extends Theorem 3 from exact ($\delta = 0$) to $\delta$-NFCE at $\delta = \Theta(|V|^{-8/3})$ ($\kappa_d$) and $\delta = \Theta(|V|^{-5/2})$ ($\kappa_+$).
3. **Sharpened Hadamard LP Gap & Exact Exponential Necessity Family:** Improves Lemma 14's uniform gap to $(\sqrt{K}(K+1)^{K/2} L_\Gamma^K)^{-1}$ and constructs an explicit $\{0,1\}$-payoff bimatrix family $(P_m, Q_m)$ ($B = L_\Gamma = 1$, $|S_m| = 6m+2$) with exact minimum regret $t^\star(S_m) = (2^{m+5} - 14m - 30)^{-1}$, certified by closed-form primal and Farkas-dual witnesses.
4. **Universal $\lfloor |V|^2/4\rfloor$ Totality, Infinite $\kappa_V$-Failure, $1/36$ $b$-ary Optimality, & Subquadratic-Slack $\mathsf{PPAD}$-Completeness:** Establishes universal totality at $\lfloor|V|^2/4\rfloor$, an infinite $\kappa_V$-failure family $\Gamma_{\mathrm{match}}(k)$, unique $1/36$ optimality at $b \in \{2,3\}$, $\mathsf{PPAD}$-completeness for every subquadratic additive slack exponent $\gamma \in (0, 2]$, and an exact decoding barrier at $\gamma = 0$.

## Reproducibility & Verification

```bash
# 1. Constructive Lean 4.36.0 formalization (20 theorems, 0 sorry, 0 Classical.choice, 0 warnings)
lean -DwarningAsError=true lean/NFCEPPADBarriers.lean

# 2. Zero-float AST-audited exact-rational verifier (16/16 SHA-256 certificates)
python verification/verify_nfce_barriers.py
# Expected Manifest SHA-256: 79e08d8b349b9f8ea34c07889728612527d52dd589afab40a76f0c59c5259626

# 3. Adversarial test suite (56 tests)
pytest -q tests/test_adversarial.py

# 4. Regenerate figures & compile PDF
python scripts/generate_figures.py
tectonic paper/main.tex
```
