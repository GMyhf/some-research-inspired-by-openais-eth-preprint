import Paper7.AlgebraMenuGeometry
import Paper7.AlgebraMenuSchedule

/-! From the actual degree-bounded original subdivision to a common
sign-independent legal host at its own printed root schedule. Choosing
the labels uses incidence averaging on the original wires themselves. -/

namespace Paper7.SourceSchedule

open SourceSeats SourceHost SourceFilling NativeNetwork Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {R V U:Type} [CommRing R] [Fintype V] [Fintype U]

abbrev oldWires (U:Type) [Fintype U] := Fintype.card (U×Bool)
abbrev k (s₀:ℕ) (U:Type) [Fintype U] := level s₀ (oldWires U)

theorem original_labels (s₀ Δ:ℕ) (own:U×Bool→V) (big:cutoff Δ≤k s₀ U)
    (deg:∀v,Fintype.card {e:U×Bool // own e=v}≤Δ) (pos:2≤Δ) :
    ∃l:V→Word (bits (k s₀ U)) 64,∃c:U→Word (bits (k s₀ U)) 64,
      ∀u v,16*oldLoad own l c u v<height (k s₀ U) := by
  classical
  have rc (u:U): Fintype.card {e:U×Bool //e.1=u}≤Δ := by
    let eq:{e:U×Bool //e.1=u} ≃ Bool := {
      toFun:=fun e=>e.val.2
      invFun:=fun v=>⟨(u,v),rfl⟩
      left_inv:=fun e=>Subtype.ext (Prod.ext e.property.symm rfl)
      right_inv:=fun _=>rfl }
    rw [Fintype.card_congr eq,Fintype.card_bool];exact pos
  obtain ⟨l,c,good⟩:=SourceLabels.choose_labels (T:=Fin (bits (k s₀ U))) (A:=Fin 64) own Prod.fst Δ deg rc
  have cc:Fintype.card (MainLayout.Label (Fin (bits (k s₀ U))) (Fin 64))=classes (k s₀ U) := by
    simp only [MainLayout.Label,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,classes,pow_mul,pow_two,mul_pow]
  refine ⟨l,c,fun u v=>?_⟩
  have h:=good u v;rw [cc] at h
  exact SourceLabels.small_class (show 0<classes (k s₀ U) by unfold classes;positivity) h (density big) (sparse big)

variable {a r b:ℕ} (own:U×Bool→V) (l:V→Word a r) (c:U→Word a r)
variable (T:(v:V)→({e:U×Bool // own e=v}→Bool)→R)
variable (small:∀v w,16*oldLoad own l c v w<SourceSeats.height a b)

include small in
theorem wire_size : Fintype.card (host own l c T b).E=(r^a)^2*SourceSeats.height a b := by
  let f:=wireCell own l c T b
  rw [←Fintype.card_congr (Equiv.sigmaFiberEquiv f),Fintype.card_sigma]
  simp_rw [show ∀q:Cell a r,Fintype.card (Fibre f q)=SourceSeats.height a b from wire_count own l c T small]
  simp [Cell,Word,pow_two]

theorem wire_additions : Fintype.card (host own l c T b).E=
    oldWires U+2*Fintype.card (Added own l c (SourceSeats.height a b)) := by
  change Fintype.card ((U×Bool) ⊕ (Added own l c (SourceSeats.height a b)×Bool))=_
  simp [Nat.mul_comm]

theorem signs_same (ha:0<a) (T':(v:V)→({e:U×Bool // own e=v}→Bool)→R) :
    (place own l c T ha small:Seat a r b→(host own l c T b).E)=place own l c T' ha small := rfl

theorem real_level {s₀ Δ:ℕ} (big:cutoff Δ≤k s₀ U)
    (row:V→Word (bits (k s₀ U)) 64) (col:U→Word (bits (k s₀ U)) 64)
    (room:∀u v,16*oldLoad own row col u v<height (k s₀ U)) :
    Nat.clog 2 (s₀+2*Fintype.card (Added own row col (height (k s₀ U))))=k s₀ U := by
  let j:=k s₀ U
  let A:(v:V)→({e:U×Bool // own e=v}→Bool)→ℤ:=fun _ _=>0
  have g:=wire_size own row col A (b:=copies j) room
  have w:=wire_additions own row col A (b:=copies j)
  have hd:(64^(bits j))^2=classes j:=by rw [←pow_mul,classes,Nat.mul_comm]
  rw [hd] at g
  change Fintype.card (host own row col A (copies j)).E=classes j*height j at g
  rw [actual_size (SourceSchedule.room big).2.1] at g
  apply original_size
  change Fintype.card (host own row col A (copies j)).E=
    oldWires U+2*Fintype.card (Added own row col (height j)) at w
  change s₀+2*Fintype.card (Added own row col (height j))+oldWires U=physical j+s₀
  calc
    _=(oldWires U+2*Fintype.card (Added own row col (height j)))+s₀ := by omega
    _=_ := congrArg (·+s₀) (w.symm.trans g)

#print axioms original_labels
#print axioms wire_size
#print axioms wire_additions
#print axioms signs_same
#print axioms real_level

end Paper7.SourceSchedule
