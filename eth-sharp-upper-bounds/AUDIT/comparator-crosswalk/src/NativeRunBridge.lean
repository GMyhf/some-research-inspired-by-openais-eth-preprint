import MachineCrosswalk
import Paper7.QuadraticVerifierPhysicalReplaySpace

/-! Specialization to the actual Paper7 finite transition table and address-based
tape semantics. The primitive program below is a proof by finite control, not an
existential trace supplied as an extra hypothesis. -/
namespace SharpETH.Crosswalk.Native
open SharpETH.Crosswalk.Machine
open OAI.Algorithms.SubexponentialSAT Computation SqrtLogSpace
open Paper7.WordSimulation Turing
noncomputable section
variable {q k : ℕ}
def lane (j : Fin (k*2)) : Fin k × Fin 2 := finProdFinEquiv.symm j
def pack (a : MultiTape.Action q k 2) : Act q (k*2) :=
  (a.register,fun j=>a.write (lane j).1 (lane j).2,fun j=>a.move (lane j).1)
def native (M : MultiTape.Machine q k 2) (start : Buf q) (seed : Fin k) : Spec q (k*2) :=
  ⟨finProdFinEquiv (seed,0),start,fun r b=>
    (M.table[MultiTape.code (Sum.elim r (fun ij:Fin k×Fin 2=>b (finProdFinEquiv ij)))]).map pack⟩
def Rep (C : MultiTape.Config q k 2) (T : Tapes (k*2)) : Prop :=
  ∀(j:Fin (k*2)) (z:ℤ), ((T j).nth z).getD false = C.tape (lane j).1 (C.head (lane j).1+z) (lane j).2
def pheads (C : MultiTape.Config q k 2) : Positions (k*2) := fun j=>C.head (lane j).1
theorem keys {C : MultiTape.Config q k 2} {T : Tapes (k*2)} (rep : Rep C T) :
    Sum.elim C.register (fun ij : Fin k×Fin 2=>heads T (finProdFinEquiv ij)) = MultiTape.read C := by
  funext i
  cases i with
  | inl r => rfl
  | inr ij => simpa [MultiTape.read,heads,lane,Tape.nth_zero] using rep (finProdFinEquiv ij) 0

theorem shifted_nth (u : Fin 3) (t : Tape Symbol) (b : Bool) (z : ℤ) :
    (shifted u (t.write (some b))).nth z =
      if z+MultiTape.displacement u=0 then some b else t.nth (z+MultiTape.displacement u) := by
  by_cases h0:u=0 <;> by_cases h1:u=1 <;>
    simp [shifted,MultiTape.displacement,h0,h1,Tape.move_left_nth,Tape.move_right_nth,Tape.write_nth,sub_eq_add_neg]

theorem rep_after {C : MultiTape.Config q k 2} {T : Tapes (k*2)} (rep : Rep C T)
    (a : MultiTape.Action q k 2) : Rep (MultiTape.applyAction a C) (tapesAfter (pack a) T) := by
  intro j z
  change ((shifted (a.move (lane j).1) ((T j).write (some (a.write (lane j).1 (lane j).2)))).nth z).getD false =
    (if C.head (lane j).1 + MultiTape.displacement (a.move (lane j).1)+z = C.head (lane j).1 then a.write (lane j).1 (lane j).2
    else C.tape (lane j).1 (C.head (lane j).1+MultiTape.displacement (a.move (lane j).1)+z) (lane j).2)
  rw [shifted_nth]
  set u:=MultiTape.displacement (a.move (lane j).1)
  by_cases e:z+u=0
  · rw [if_pos e,if_pos (by omega)];rfl
  · rw [if_neg e,if_neg (by omega),rep]
    congr 1; omega

theorem pos_after (a : MultiTape.Action q k 2) (C : MultiTape.Config q k 2) :
    posAfter (pack a) (pheads C) = pheads (MultiTape.applyAction a C) := rfl

def Boundary (M : MultiTape.Machine q k 2) (start : Buf q) (seed : Fin k) (C : MultiTape.Config q k 2)
    (c : LocatedCfg (machine (native M start seed))) : Prop :=
  ∃ T, Rep C T ∧ At (native M start seed) (boundary C.register) T (pheads C) c
theorem native_live (M : MultiTape.Machine q k 2) (start : Buf q) (seed : Fin k) (C : MultiTape.Config q k 2)
    (c : LocatedCfg (machine (native M start seed))) (hb:Boundary M start seed C c)
    (live : (M.table[MultiTape.code (MultiTape.read C)]).isSome) :
    ∃ e, Trace (locatedStep (machine (native M start seed))) (3*(k*2)+2) c e ∧ Boundary M start seed (MultiTape.step M C) e := by
  obtain ⟨T,rep,at_⟩:=hb
  cases tab : M.table[MultiTape.code (MultiTape.read C)] with
  | none => simp [tab] at live
  | some a =>
    have hit : (native M start seed).delta C.register (heads T)=some (pack a) := by
      unfold native
      simp only [keys rep,tab,Option.map_some]
    obtain ⟨e,he,ea⟩:=macro_exact (native M start seed) _ _ _ c at_ _ hit
    have src : MultiTape.step M C=MultiTape.applyAction a C := by simp [MultiTape.step,MultiTape.result,tab]
    exact ⟨e,he,by rw [src];exact ⟨_,rep_after rep a,ea⟩⟩

abbrev block (k:ℕ) := 3*(k*2)+2
theorem complete_blocks (M : MultiTape.Machine q k 2) (start : Buf q) (seed : Fin k) (C : MultiTape.Config q k 2)
    (c : LocatedCfg (machine (native M start seed))) (initial:Boundary M start seed C c) (t:ℕ)
    (live : ∀u<t,(M.table[MultiTape.code (MultiTape.read (MultiTape.run M C u))]).isSome) :
    ∃ e, Trace (locatedStep (machine (native M start seed))) (block k*t) c e ∧ Boundary M start seed (MultiTape.run M C t) e := by
  induction t with
  | zero => exact ⟨c,.refl _,initial⟩
  | succ t ih =>
    obtain ⟨d,hd,ha⟩:=ih (fun u hu=>live u (by omega))
    obtain ⟨e,he,ea⟩:=native_live M start seed _ d ha (live t (by omega))
    exact ⟨e,by simpa only [Nat.mul_succ] using hd.trans he,ea⟩
open Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
def Radius {m : PrimitiveMachine} (W:ℕ) (c:LocatedCfg m) : Prop :=
  ∀i,-(W:ℤ)≤c.position i ∧ c.position i≤(W:ℤ)
theorem boundary_radius (M : MultiTape.Machine q k 2) (start : Buf q) (seed : Fin k)
    {C : MultiTape.Config q k 2} {c : LocatedCfg (machine (native M start seed))} (hb:Boundary M start seed C c)
    {W:ℕ} (src : ∀ i,-(W:ℤ)≤ C.head i ∧ C.head i≤(W:ℤ)) : Radius W c := by
  obtain ⟨_,_,_,_,hp⟩:=hb
  intro i
  rw [hp]
  exact src (lane i).1
theorem radius_chunk {m : PrimitiveMachine} {c d : LocatedCfg m} {W u B:ℕ} (at_:Radius W c)
    (hu:u≤B) (ht:Trace (locatedStep m) u c d) : Radius (W+B) d := by
  intro i
  have h:=locatedTrace_position_bounds ht i
  have h0:=at_ i
  push_cast
  omega
theorem blocks_radius (M : MultiTape.Machine q k 2) (start : Buf q) (seed : Fin k) (C : MultiTape.Config q k 2)
    (c : LocatedCfg (machine (native M start seed))) (initial:Boundary M start seed C c) (t W:ℕ)
    (live : ∀u<t,(M.table[MultiTape.code (MultiTape.read (MultiTape.run M C u))]).isSome)
    (span : Contained M C t W) :
    ∀v e, v≤block k*t → Trace (locatedStep (machine (native M start seed))) v c e → Radius (W+block k) e := by
  induction t with
  | zero =>
    intro v e hv tr
    have hv':v=0:=by simpa using hv
    subst v
    exact radius_chunk (boundary_radius M start seed initial (span 0 le_rfl)) (Nat.zero_le _) tr
  | succ t ih =>
    have live' : ∀u<t,(M.table[MultiTape.code (MultiTape.read (MultiTape.run M C u))]).isSome:=fun u hu=>live u (by omega)
    have span' : Contained M C t W:=fun u hu=>span u (by omega)
    obtain ⟨d,hd,ha⟩:=complete_blocks M start seed C c initial t live'
    have base:=boundary_radius M start seed ha (span t (by omega))
    intro v e hv tr
    have bound_ := trace_prefix_bound_trans hd (ih live' span') (fun _ _ hx ht=>radius_chunk base hx ht)
    exact bound_ v e ((Nat.mul_succ (block k) t) ▸ hv) tr

theorem stopped_steady (M : MultiTape.Machine q k 2) (C : MultiTape.Config q k 2) (u n:ℕ)
    (ht:M.table[MultiTape.code (MultiTape.read (MultiTape.run M C u))]=none) :
    MultiTape.run M C (u+n)=MultiTape.run M C u := by
  induction n with
  | zero => rfl
  | succ n ih => change MultiTape.step M (MultiTape.run M C (u+n))=_;rw [ih,MultiTape.halted _ _ ht]

set_option maxHeartbeats 1400000 in
/-- Actual located execution to the final, fully read dispatch state, preserving the
entire returned file. Register/table dispatch is none (ordinary source stop).
There is no hypothesis of earlier liveness; source stuttering is handled by the
first halting time. The primitive phase is spliced *before* its terminal action,
at which point a combined controller may take the output transition. -/
theorem stopped_middle (M : MultiTape.Machine q k 2) (start : Buf q) (seed : Fin k) (C : MultiTape.Config q k 2)
    (c : LocatedCfg (machine (native M start seed))) (initial:Boundary M start seed C c) (t W:ℕ)
    (stop:M.table[MultiTape.code (MultiTape.read (MultiTape.run M C t))]=none) (span:Contained M C t W) :
    let S:=MultiTape.run M C t
    ∃ u≤t,∃ e T, Rep S T ∧
      Trace (locatedStep (machine (native M start seed))) (block k*u+k*2) c e ∧
      At (native M start seed) (rd (maxIx (k*2)) S.register (heads T)) T (pheads S) e ∧
      (native M start seed).delta S.register (heads T)=none ∧
      ∀ v d, v≤block k*u+k*2 → Trace (locatedStep (machine (native M start seed))) v c d → Radius (W+block k) d := by
  classical
  dsimp only
  let P : ℕ→Prop:=fun u=>M.table[MultiTape.code (MultiTape.read (MultiTape.run M C u))]=none
  have exists_ : ∃u,P u := ⟨t,stop⟩
  let u:=Nat.find exists_
  have hu:u≤t:=Nat.find_min' exists_ stop
  have huStop:M.table[MultiTape.code (MultiTape.read (MultiTape.run M C u))]=none:=Nat.find_spec exists_
  have live:∀v<u,(M.table[MultiTape.code (MultiTape.read (MultiTape.run M C v))]).isSome := by
    intro v hv
    have ne : ¬P v:=Nat.find_min exists_ hv
    cases ht:M.table[MultiTape.code (MultiTape.read (MultiTape.run M C v))] with
    | none => exact False.elim (ne ht)
    | some a => rfl
  have span':Contained M C u W:=fun v hv=>span v (hv.trans hu)
  have stable : MultiTape.run M C t = MultiTape.run M C u := by
    have hz:=stopped_steady M C u (t-u) huStop
    rwa [Nat.add_sub_of_le hu] at hz
  obtain ⟨d,hd,hb⟩:=complete_blocks M start seed C c initial u live
  have hr:=boundary_radius M start seed hb (span' u le_rfl)
  obtain ⟨T,rep,at_⟩:=hb
  obtain ⟨e,he,ea⟩:=dispatch (native M start seed) _ T _ d at_
  have delta:(native M start seed).delta (MultiTape.run M C u).register (heads T)=none:=by
    unfold native
    simp only [keys rep,huStop,Option.map_none]
  rw [stable]
  refine ⟨u,hu,e,T,rep,hd.trans he,ea,delta,?_⟩
  exact trace_prefix_bound_trans hd (blocks_radius M start seed C c initial u W live span')
    (fun v d hv tr=>radius_chunk hr (by dsimp only [block];omega) tr)

end
end SharpETH.Crosswalk.Native
#print axioms SharpETH.Crosswalk.Native.native_live
#print axioms SharpETH.Crosswalk.Native.blocks_radius
#print axioms SharpETH.Crosswalk.Native.stopped_middle
