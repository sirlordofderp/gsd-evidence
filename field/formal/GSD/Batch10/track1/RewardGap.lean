import Mathlib.Tactic

namespace GSD10.RewardGap

variable {I S : Type*} [Fintype I] [DecidableEq S]
def mismatch (z t : I → S) := (Finset.univ.filter (fun i => z i ≠ t i)).card

theorem no_loss_iff (z t : I → S) : mismatch z t = 0 ↔ z = t := by
  simp [mismatch,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem partition (z t : I → S) :
    (Finset.univ.filter (fun i => z i = t i)).card + mismatch z t = Fintype.card I := by
  classical
  exact Finset.filter_card_add_filter_neg_card_eq_card (fun i => z i = t i)

theorem reward_gap (z t : I → S) (eta q : ℝ) (hq : 0 < q) :
    eta - eta * ((Finset.univ.filter (fun i => z i = t i)).card : ℝ)/q
    = eta * (mismatch z t : ℝ)/q + eta * (q - Fintype.card I)/q := by
  have h := partition z t
  have hh : ((Finset.univ.filter (fun i => z i = t i)).card : ℝ) + (mismatch z t : ℝ) = Fintype.card I := by exact_mod_cast h
  field_simp; nlinarith [congrArg (fun x : ℝ => eta*x) hh]

theorem strict_loss (z t : I → S) (eta : ℝ) (he : 0 < eta) (hq : 0 < Fintype.card I) (hne : z ≠ t) :
    0 < eta - eta * ((Finset.univ.filter (fun i => z i = t i)).card : ℝ)/(Fintype.card I) := by
  have hq' : 0 < (Fintype.card I : ℝ) := by exact_mod_cast hq
  rw [reward_gap z t eta _ hq']
  have hm : 0 < mismatch z t := Nat.pos_of_ne_zero (fun h => hne ((no_loss_iff z t).1 h))
  simp only [sub_self,mul_zero,zero_div,add_zero]
  exact div_pos (mul_pos he (by exact_mod_cast hm)) hq'

end GSD10.RewardGap
