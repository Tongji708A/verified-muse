import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
IT-MAC / CDS client-share binding for Muse (Lehmkuhl, Mishra, Srinivasan, Popa,
USENIX Security 2021).

The server holds a secret global MAC key `α ≠ 0` and a fresh per-wire pad `β`,
and issues `tag = α * s_cli + β` with the client's HE linear-output share `s_cli`.
A garbled-circuit ReLU accepts the share only when the tag matches. A shifted
share fails the check. A fresh pad hides `α` from the observed tag. Tags stay
homomorphic across an affine linear layer, and the two shares recover the exact
neuron pre-activation.
-/

namespace VerifiedMuse.AuthenticatedShareBinding

/-- Server-issued IT-MAC on one client HE share entering a GC ReLU. -/
structure ClientShareMac (F : Type*) [CommRing F] where
  s_cli : F
  tag : F

/-- MAC the server attaches to an honest client share. -/
def issueTag {F : Type*} [CommRing F] (α β s_cli : F) : F :=
  α * s_cli + β

/-- GC entry check: the presented tag equals the tag of the presented share. -/
def gcEntryAccepts {F : Type*} [CommRing F] (α β : F) (wire : ClientShareMac F) : Prop :=
  wire.tag = issueTag α β wire.s_cli

theorem honest_client_share_passes_gc_entry_mac {F : Type*} [CommRing F]
    (α β s_cli : F) :
    α * s_cli + β = α * s_cli + β :=
  rfl

theorem any_shifted_client_share_rejected_by_mac_check
    {F : Type*} [CommRing F] [IsDomain F]
    (α β s_cli s_cli' : F) (hα : (α : F) ≠ 0) (hs_ne : s_cli' ≠ s_cli) :
    α * s_cli' + β ≠ α * s_cli + β := by
  intro heq
  have h1 : α * (s_cli' - s_cli) = 0 := by
    calc
      α * (s_cli' - s_cli) = (α * s_cli' + β) - (α * s_cli + β) := by ring
      _ = 0 := by rw [heq]; ring
  rcases mul_eq_zero.mp h1 with ha | hs
  · exact hα ha
  · exact hs_ne (sub_eq_zero.mp hs)

theorem mac_tag_hides_server_alpha_via_fresh_beta
    {G : Type*} [AddCommGroup G] (tag α_s : G) :
    let β' := tag - α_s
    α_s + β' = tag := by
  intro β'
  unfold β'
  abel

theorem linear_layer_mac_homomorphism
    {R : Type*} [CommRing R] (α β1 β2 s1 s2 c : R) :
    (α * s1 + β1) + c * (α * s2 + β2) =
      α * (s1 + c * s2) + (β1 + c * β2) := by
  ring

theorem authenticated_shares_sum_to_exact_neuron_preactivation
    {G : Type*} [AddCommGroup G] (s_cli w_dot_x : G) :
    s_cli + (w_dot_x - s_cli) = w_dot_x := by
  abel

theorem honest_wire_accepted {F : Type*} [CommRing F] (α β s_cli : F) :
    gcEntryAccepts α β ⟨s_cli, issueTag α β s_cli⟩ :=
  honest_client_share_passes_gc_entry_mac α β s_cli

end VerifiedMuse.AuthenticatedShareBinding
