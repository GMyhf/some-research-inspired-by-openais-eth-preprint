import Paper7.AlgebraPermissionCoreSwitches
import Paper7.AlgebraPermissionCoreModels

/-! All physically allowed internal bits stay free, including edges
leaving the designated exit towards the arena. A spanning tour must use
that exit to leave. Count the resulting original cloned CNF exactly. -/
namespace Paper7.PermissionCorePhysical

open Finset Equiv CycleCompletion SixSwitch PermissionCoreSegment
  PermissionCoreSwitches CopyCuts
open scoped Classical BigOperators

variable {V I:Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (S:Blocks I V) {R:Finset V} {a d:R} (base:Segment (⟨S.tour,S.spanning⟩:Spanning V) R a d)
  (far:∀p,S.port p∉R) (G:R→R→Prop) (sign:I→Bool→Bool)

noncomputable def raw (d:R) (x y:V) : Prop :=
  if hx:x∈R then if hy:y∈R then G ⟨x,hx⟩ ⟨y,hy⟩ else x=d.val ∧ PermissionRepairSwitch.enabled S sign x y
  else PermissionRepairSwitch.enabled S sign x y

include base far in
omit [Fintype I] [DecidableEq I] in
theorem graph_iff (f:Spanning V) :
    (∀x,raw S G sign d x (f.val x)) ↔ ∀x,graph S G sign d x (f.val x) := by
  have other:Other S d.val:=fun b j eq=>far _ ((show d.val=S.port (b,j.castSucc) from eq) ▸ d.property)
  constructor
  · intro ok
    have confined (x:R) (ne:x≠d) : f.val x.val∈R ∧ G x ⟨f.val x.val,by
        by_contra out
        exact ne (Subtype.ext (by have h:=ok x.val;simp only [raw,dif_pos x.property,dif_neg out] at h;exact h.1))⟩ := by
      have h:=ok x.val
      by_cases in_:f.val x.val∈R
      · exact ⟨in_,(dif_pos in_).mp ((dif_pos x.property).mp h)⟩
      · exact (ne (Subtype.ext ((dif_neg in_).mp ((dif_pos x.property).mp h)).1)).elim
    obtain ⟨z,hz,out⟩:=PermissionCoreOrbit.escape f R a base.proper
    have ed:(⟨z,hz⟩:R)=d:=by by_contra n;exact out (confined _ n).1
    have leaves_:f.val d.val∉R:=by simpa only [←ed] using out
    intro x
    by_cases pin:internal R d x
    · let i:R:=⟨x,pin.1⟩
      have h:=confined i (fun e=>pin.2 (congrArg Subtype.val e))
      exact (dif_pos pin).mpr ⟨⟨f.val x,h.1⟩,rfl,h.2⟩
    · apply (dif_neg pin).mpr
      by_cases inside:x∈R
      · have eq:x=d.val:=by by_contra ne;exact pin ⟨inside,ne⟩
        subst x;exact ((dif_neg leaves_).mp ((dif_pos d.property).mp (ok d.val))).2
      · exact (dif_neg inside).mp (ok x)
  · intro ok x
    by_cases pin:internal R d x
    · obtain ⟨v,eq,bit⟩:=(dif_pos pin).mp (ok x)
      have inside:f.val x∈R:=eq ▸ v.property
      exact (dif_pos pin.1).mpr ((dif_pos inside).mpr (by simpa only [←eq] using bit))
    · have outside:PermissionRepairSwitch.enabled S sign x (f.val x):=(dif_neg pin).mp (ok x)
      by_cases within:x∈R
      · have eq:x=d.val:=by by_contra ne;exact pin ⟨within,ne⟩
        subst x
        have out:f.val d.val∉R:=fun h=>leaves base ((outside.1.2 other) ▸ h)
        exact (dif_pos d.property).mpr ((dif_neg out).mpr ⟨rfl,outside⟩)
      · exact (dif_neg within).mpr outside

noncomputable def count {X:Type} [Fintype X] (G:X→X→Prop) (a d:X) : ℕ :=
  Nat.card {p:Spanning X // p.val d=a ∧ ∀x:X,x≠d→G x (p.val x)}

variable {N K:ℕ} (T:Blocks I (Fin N)) {arena:Finset (Fin N)} {first last:arena}
  (seg:Segment (⟨T.tour,T.spanning⟩:Spanning (Fin N)) arena first last)
  (off:∀p,T.port p∉arena) (H:arena→arena→Prop) (signal:I→Bool→Bool)
  (root:Fin N) (bits:Port N K→Bool)

set_option maxHeartbeats 1500000 in
include seg off in
theorem original (large:2≤N) (values:∀e:Edge N,(∀j,bits (e,j)=true)↔raw T H signal last e.val.1 e.val.2) :
    countCNF root bits=count H first last*∏i,((signal i false).toNat+(signal i true).toNat) := by
  have nodes:=PermissionCoreModels.count root bits (raw T H signal last) large values
  let e:{f:Spanning (Fin N) // ∀x,raw T H signal last x (f.val x)}≃Tour T H signal last:=
    Equiv.subtypeEquivRight (graph_iff T seg off H signal)
  have census:=nodes.trans (Nat.card_congr (e.trans (equivalence T seg off H signal).symm))
  rw [Nat.card_prod] at census
  change countCNF root bits=Nat.card (pattern signal)*count H first last at census
  rw [census,mul_comm]
  apply congrArg (fun n=>count H first last*n)
  change Nat.card ((i:I)→{b:Bool // signal i b=true})=_
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  exact prod_congr rfl (fun _ _=>HCSwitch.local_choices _)

#print axioms graph_iff
#print axioms original
end Paper7.PermissionCorePhysical
