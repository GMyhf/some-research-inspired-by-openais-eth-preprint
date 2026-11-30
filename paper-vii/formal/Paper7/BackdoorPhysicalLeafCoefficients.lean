import Paper7.BackdoorPhysicalLeafEvaluate

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafSource
open Explicit RankReduction RankReduction.Physical.GateQueries SelectedInterpolation

def sampledRow (L:Input n r) (B z:Support n) (j:Fin r):Poly Bᶜ.card:=sample (fun y=>sparseEval (L j) (merge B z y))
theorem const_sample (L:Input n r) (B z:Support n) (j:Fin r):
    Tape.bit (sampledRow L B z j).c=sampleBit L B z j Bᶜ.card Bᶜ.card:=by
  rw [sample_value,point_zero];rfl
theorem lin_sample (L:Input n r) (B z:Support n) (j:Fin r) (i:Fin Bᶜ.card):
    Tape.bit ((sampledRow L B z j).l i)=((sampleBit L B z j i.val Bᶜ.card) ^^ sampleBit L B z j Bᶜ.card Bᶜ.card):=by
  simp only [sample_value,point_single,point_zero,sampledRow,sample,poly_l,Vector.getElem_ofFn,field_sub]
theorem quad_sample (L:Input n r) (B z:Support n) (j:Fin r) (a b:Fin Bᶜ.card):
    Tape.bit ((sampledRow L B z j).q a b)=if a.val<b.val then
      (((sampleBit L B z j a.val b.val ^^ sampleBit L B z j a.val Bᶜ.card) ^^ sampleBit L B z j b.val Bᶜ.card) ^^ sampleBit L B z j Bᶜ.card Bᶜ.card) else false:=by
  by_cases lt:a<b
  · simp only [sampledRow,sample,poly_q,Vector.getElem_ofFn,lt,if_true,Tape.bit_add,field_sub,sample_value,point_single,point_zero,point_pair,show a.val<b.val from lt]
  · simp only [sampledRow,sample,poly_q,lt,if_false,show ¬a.val<b.val from lt];decide

namespace Pins
open NativeBinary CircuitLanguages.Preparation WordSimulation.MultiTape CounterCode.Stmt.Emitter
open ResidueVerdict

def linear (l:Layout k) (j d i dst:Term k):Family k:=
  PermissionModulusFold.pair dst Bool.xor (evaluate l j i d dst) (evaluate l j d d (next dst))
def mixed (l:Layout k) (j d a b dst:Term k):Family k:=
  let ev:=fun x y dest=>evaluate l j x y dest
  let add:=fun acc x y=>PermissionModulusFold.pair dst Bool.xor acc (ev x y (next dst))
  .branch ((a.plus (.constant 1)).minus b) (.constant 0)
    (add (add (add (ev a b dst) a d) b d) d d) (put dst false)

theorem constant_read {l:Layout k} {L:Input n r} {B z:Support n} (s:Seen l v m cap L B z) (j d dst:Term k)
    (row:Fin r) (ix:j.eval v=row.val) (dim:d.eval v=Bᶜ.card) (high:cap≤dst.eval v):
    Works cap (evaluate l j d d dst) dst v m (Tape.bit (sampledRow L B z row).c):=by
  have fit:Bᶜ.card≤n:=by simpa using Finset.card_le_univ Bᶜ
  rw [const_sample,←dim];exact evaluated s j d d dst row ix (dim.le.trans fit) (dim.le.trans fit) high

theorem linear_read {l:Layout k} {L:Input n r} {B z:Support n} (s:Seen l v m cap L B z) (j d i dst:Term k)
    (row:Fin r) (coord:Fin Bᶜ.card) (ix:j.eval v=row.val) (dim:d.eval v=Bᶜ.card) (at_:i.eval v=coord.val) (high:cap≤dst.eval v):
    Works cap (linear l j d i dst) dst v m (Tape.bit ((sampledRow L B z row).l coord)):=by
  have fit:Bᶜ.card≤n:=by simpa using Finset.card_le_univ Bᶜ
  have h:cap≤(next dst).eval v:=high.trans (Nat.le_succ _)
  rw [lin_sample,←at_,←dim];apply PermissionModulusFold.pair_value cap dst Bool.xor _ _ v m high
  · exact evaluated s j i d dst row ix (at_.le.trans (coord.isLt.le.trans fit)) (dim.le.trans fit) high
  · exact evaluated s j d d (next dst) row ix (dim.le.trans fit) (dim.le.trans fit) h

theorem mixed_read {l:Layout k} {L:Input n r} {B z:Support n} (s:Seen l v m cap L B z) (j d a b dst:Term k)
    (row:Fin r) (i h:Fin Bᶜ.card) (ix:j.eval v=row.val) (dim:d.eval v=Bᶜ.card) (ai:a.eval v=i.val) (bh:b.eval v=h.val) (high:cap≤dst.eval v):
    Works cap (mixed l j d a b dst) dst v m (Tape.bit ((sampledRow L B z row).q i h)):=by
  have fit:Bᶜ.card≤n:=by simpa using Finset.card_le_univ Bᶜ
  have high':cap≤(next dst).eval v:=high.trans (Nat.le_succ _)
  have u:=ai.le.trans (i.isLt.le.trans fit);have w:=bh.le.trans (h.isLt.le.trans fit);have p:=dim.le.trans fit
  rw [quad_sample,←ai,←bh,←dim]
  by_cases yes:a.eval v<b.eval v
  · rw [if_pos yes]
    have one:=evaluated s j a b dst row ix u w high
    have two:=PermissionModulusFold.pair_value cap dst Bool.xor _ _ v m high _ _ one (evaluated s j a d (next dst) row ix u p high')
    have three:=PermissionModulusFold.pair_value cap dst Bool.xor _ _ v m high _ _ two (evaluated s j b d (next dst) row ix w p high')
    have four:=PermissionModulusFold.pair_value cap dst Bool.xor _ _ v m high _ _ three (evaluated s j d d (next dst) row ix p p high')
    intro old equal;simpa only [mixed,Family.rows,Term.minus,Term.plus,Term.eval,Bin.eval,Nat.sub_eq_zero_iff_le,show a.eval v+1≤b.eval v from yes,if_true] using four old equal
  · rw [if_neg yes];intro old equal
    simpa only [mixed,Family.rows,Term.minus,Term.plus,Term.eval,Bin.eval,Nat.sub_eq_zero_iff_le,show ¬a.eval v+1≤b.eval v from yes,if_false] using ResidueVerdict.constant cap dst v m false old equal

end Pins
end Paper7.QuadraticVerifier.BackdoorCount.LeafSource
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Pins.mixed_read

