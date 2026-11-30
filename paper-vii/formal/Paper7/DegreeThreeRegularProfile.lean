import Paper7.DegreeThreeRegularBase
import Paper7.DegreeThreeRegularXor
import Paper7.DegreeThreeRegularDiamond
import Paper7.DegreeThreePlaneNumbered

/-! All intermediate crossing graphs carry the original three
exceptional vertex IDs. The new crossing vertices retain all of
their named incident edges until the final simple graph is reached. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Regular
open PlaneDrawing.Numeric PlaneCross
open scoped Classical
variable {L:Type} {W:Wired L} {C:Code L} {N:ℕ}
structure Profile (N:ℕ) (R:View W C):Prop where
  reserve:N≤C.n
  loop:W.G.Loopless
  degree:∀v,W.G.Degree v=if selected N (R.v v) then 2 else 3
  through:∀v,Through W.G v
theorem root_profile (n m:ℕ):Profile (Base.N n m) (base n m).view:=
  ⟨le_rfl,Base.loopless,base_degree,base_through⟩
variable {R:View W C}
theorem added_exterior (h:Profile N R) (i:ℕ):¬selected N (C.n+i):=fun u=>
  Nat.not_lt_of_ge (h.reserve.trans (Nat.le_add_right ..)) u.2
theorem profile_xor (h:Profile N R) (p:Wired.Pair L):Profile N (xorView R p):=by
  let a:=W.signal p.val.1;let b:=W.signal p.val.2
  have ne:a≠b:=fun e=>p.property (W.signal.injective e)
  refine ⟨h.reserve.trans (Nat.le_add_right ..),XorGraph.loopless W.G a b h.loop,?_,?_⟩
  · rintro (v|i)
    · exact (Xor.old W.G a b v h.loop ne).trans (h.degree v)
    · change (XorGraph.graph W.G a b).Degree (.inr i)=if selected N (C.n+i.val) then 2 else 3
      rw [if_neg (added_exterior h _)];exact Xor.fresh W.G a b i
  · rintro (v|i)
    · exact Xor.old_through W.G a b v (h.through v)
    · exact Xor.fresh_through W.G a b i
theorem profile_diamond (h:Profile N R) (l:L):Profile N (diamondView R l):=by
  let a:=W.signal l
  refine ⟨h.reserve.trans (Nat.le_add_right ..),Diamond.loopless W.G a h.loop,?_,?_⟩
  · rintro (v|i)
    · exact (SplitArc.old W.G a v h.loop).trans (h.degree v)
    · change (Diamond.graph W.G a).Degree (.inr i)=if selected N (C.n+i.val) then 2 else 3
      rw [if_neg (added_exterior h _)];exact SplitArc.fresh W.G a i
  · rintro (v|i)
    · exact SplitArc.old_through W.G a v (h.through v)
    · exact SplitArc.fresh_through W.G a i
theorem profile_all (h:Profile N R):Profile N (allView R):=⟨h.reserve,h.loop,h.degree,h.through⟩
theorem profile_deck (h:Profile N R) (track:ℕ→L):(k:ℕ)→Profile N (deckView R track k)
  | 0=>h
  | k+1=>profile_diamond (profile_deck h track k) _
theorem profile_compile (h:Profile N R) (ps:List (Wired.Pair L)):Profile N (compileView R ps):=by
  induction ps generalizing W C with
  | nil=>exact h
  | cons p ps ih=>exact ih (profile_xor h p)
theorem profile_path (P:Presentation W) (h:Profile N P.view) (a b:W.E) (ne:a≠b) (es:List (W.E×Bool)):
    Profile N (P.path a b ne es).view:=
  profile_compile (profile_deck (profile_all h) _ es.length) _
theorem profile_schedule (P:Presentation W) (h:Profile N P.view) (rank:Wired.Pair L→ℕ):
    (ps:List (Wired.Pair L))→Profile N (P.schedule rank ps).view
  | []=>h
  | _p::ps=>profile_path _ (profile_schedule P h rank ps) _ _ _ _
theorem original {n m:ℕ} (T:ExactTable n m):Profile (Base.N n m) (PlaneDrawing.Numeric.crossed T).view:=
  profile_schedule _ (root_profile n m) _ _
end Paper7.DegreeThreeHamiltonian.Regular
#print axioms Paper7.DegreeThreeHamiltonian.Regular.original
