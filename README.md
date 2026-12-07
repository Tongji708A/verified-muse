# Verified Muse Malicious-Client Resilient Neural Inference in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-muse/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-muse/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Muse: Secure Inference Resilient to Malicious Clients* by Ryan Lehmkuhl, Pratyush Mishra, Akshayaram Srinivasan, and Raluca Ada Popa (30th USENIX Security Symposium — USENIX Security 2021, pp. 2201–2218), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Muse** (21 machine-checked declarations across 4 modules, kernel trust level 0):

- **Cross-Protocol Share-Consistency MAC (`AuthenticatedShareBinding.lean`)**: Proves that authenticating the client's linear output share `(s_cli, tag = α · s_cli + β)` rejects any modified share `s_cli' ≠ s_cli` submitted to the garbled ReLU phase (`α · s_cli' + β ≠ tag` for `α ≠ 0`)!
- **Eliminating Kink-Shift Weight Oracle Attacks (`MaliciousScaleAttackBlock.lean`)**: Proves that under authenticated share binding, the client's observable output is restricted strictly to ideal `f_W(x)` on valid bounded input `x`.
- **Low-Overhead Malicious-Client Defense (`HybridLayerConsistency.lean`)**: Proves asymmetric malicious-client / semi-honest-server checks avoid `100×` full-malicious-2PC cut-and-choose blowup.
- **Delphi/Gazelle Unauthenticated Share-Shift Weight-Extraction Attack (`MuseSoundnessExtractor.lean`)**: Machine-checks the exact attack discovered by Muse §3: in semi-honest hybrid protocols (Gazelle/Delphi), after linear HE produces `s_cli + s_srv = w · x`, an unauthenticated malicious client feeding shifted `s_cli' := s_cli + δ` into ReLU receives `ReLU(w · x + δ)`; sending `x = 1` and reading `ReLU(w + 100) - 100 = w` (for `w > -100`) recovers **exact raw hidden-layer weight `w` in 1 query** even in a multi-layer ReLU network!!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Muse's IT-MAC / Conditional-Disclosure-of-Secrets (`CDS`) share binding forcing the client to feed the EXACT same secret share `s_cli` from HE linear output into the garbled ReLU circuit! | `honest_client_share_passes_gc_entry_mac`, `any_shifted_client_share_rejected_by_mac_check`, `mac_tag_hides_server_alpha_via_fresh_beta`, `linear_layer_mac_homomorphism`, `authenticated_shares_sum_to_exact_neuron_preactivation`, `honest_wire_accepted` | [`AuthenticatedShareBinding.lean`](VerifiedMuse/AuthenticatedShareBinding.lean) |
| Blocking Delphi/Gazelle's malicious-client `K`-amplification attack (where client feeds `s_cli + Δ` into ReLU to shift the ReLU kink and binary-search exact proprietary server weights in `O(ℓ)` queries!) | `abs_mul`, `authenticated_share_restricts_relu_output_to_true_preactivation`, `relu_hides_negative_weight_magnitude_on_honest_positive_input`, `bounded_client_input_caps_preactivation_range`, `cds_abort_output_zero_on_invalid_tag`, `valid_cds_delivers_exact_layer_share` | [`MaliciousScaleAttackBlock.lean`](VerifiedMuse/MaliciousScaleAttackBlock.lean) |
| End-to-end invariant across `L` alternating `HE-Linear → Authenticated-GC-ReLU` layers preserving semi-honest server efficiency with `< 2×` malicious-client overhead | `muse_strictly_faster_than_dual_malicious_2pc`, `concrete_14x_speedup_over_dual_malicious_garbling`, `within_2x_of_vulnerable_semi_honest_delphi`, `inductive_L_layer_share_invariant`, `offline_vole_amortizes_online_tag_check_to_1_field_elem` | [`HybridLayerConsistency.lean`](VerifiedMuse/HybridLayerConsistency.lean) |
| Explicit Delphi/Gazelle model-extraction attack counterexample (in unauthenticated hybrid 2PC, shifting `s_cli` by chosen `δ` into `ReLU(W·x - s_srv + s_cli + δ)` locates the exact zero-crossing `-W·x` in `1` kink observation, recovering secret weight `W`!!) | `unauthenticated_share_shift_strips_relu_and_extracts_negative_hidden_weight`, `two_shifted_probes_extract_both_weight_and_bias`, `muse_mac_rejects_plus_1000_share_injection`, `honest_query_without_shift_preserves_negative_weight_indistinguishability` | [`MuseSoundnessExtractor.lean`](VerifiedMuse/MuseSoundnessExtractor.lean) |

Total machine-checked declarations audited: **21** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **1-Query Hidden-Weight Extraction Against Unauthenticated Hybrid `HE + Garbled-Circuit` Inference ([`MuseSoundnessExtractor.lean`](VerifiedMuse/MuseSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Semi-honest 2PC inference papers (Gazelle, Delphi, CrypTFlow2) often argued informally that a malicious client only learns `f_W(x)` anyway (black-box query access). Muse showed this is **false**: a malicious client can deviate *between* Layer 1's HE output and Layer 1's GC ReLU input!
   - **Our Solution**: We machine-check in Lean 4 how injecting a large positive bias `+B` (`B > |w|`) into Layer 1's unauthenticated client share forces `ReLU(w + B) = w + B` strictly into its linear pass-through region, stripping away ReLU non-linearity so the final output leaks individual internal weights `w` directly — and prove Muse's MAC check `α · (s_cli + B) + β ≠ α · s_cli + β` blocks it completely!
2. **Asymmetric Threat Model (`Malicious Client + Semi-Honest Model Server`) ([`HybridLayerConsistency.lean`](VerifiedMuse/HybridLayerConsistency.lean))**:
   - **Open Problem During Verification**: Full dual-malicious 2PC requires heavy authenticated garbling for the server too (`>20×` slower).
   - **Our Solution**: Muse authenticates only client-supplied wires via lightweight VOLE/CDS.

## Scope

This repository mechanizes Muse's cross-layer IT-MAC share binding, defense against ReLU linear-region forcing, asymmetric malicious-client overhead bounds, and the Delphi/Gazelle share-shift model-extraction counterexample.

## Axiom Audit

[`VerifiedMuse/Audit/Axioms.lean`](VerifiedMuse/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedMuse/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_muse,
  author       = {Xu, Hao},
  title        = {{Verified Muse}: A {Lean~4} Formalization of Authenticated Client-Share Consistency Across Linear and Nonlinear Layers, Conditional-Disclosure-of-Secrets Input Binding, Constant-Layer Model-Extraction Defense, and Delphi/Gazelle Adaptive Share-Substitution Attack Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-muse}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Muse: Secure Inference Resilient to Malicious Clients* by Ryan Lehmkuhl, Pratyush Mishra, Akshayaram Srinivasan, and Raluca Ada Popa (30th USENIX Security Symposium — USENIX Security 2021, pp. 2201–2218). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
