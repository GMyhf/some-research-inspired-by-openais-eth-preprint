import Paper7.QuadraticVerifierPhysicalMaskBits
import Paper7.NativeBinaryCopy
import Paper7.NativeBinaryAddTemplate

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Cuboid Interpreter

def advanceMask (R ms base : Term k):Family k:=
  let z:=successor base;let dest:=z.plus R;let scratch:=dest.plus R
  .seq (flagLine R ms base) (.seq (NativeBinary.zeroTemplate R z) (.seq (NativeBinary.addTemplate R ms z dest scratch true)
    (.seq (NativeBinary.copyTemplate R dest ms) (NativeBinary.gateTemplate base base (.constant 0) (fun a _=>a)))))

theorem incremented (R ms base : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (r num : ℕ) (sz:R.eval v=r)
    (small:num<2^r) (nonzero:0<ms.eval v) (fits:ms.eval v+r≤base.eval v) (oldMask:Mask old (base.eval v) (ms.eval v) (character r num)):
    let m:=rows 0 old ((advanceMask R ms base).rows v)
    m 0=decide (num+1=2^r) ∧ Mask m (base.eval v) (ms.eval v) (character r (num+1)) ∧
    ∀j<base.eval v,j≠0→(j<ms.eval v ∨ ms.eval v+r≤j)→m j=old j:=by
  let a:=ms.eval v;let b:=base.eval v;let z:=b+1;let d:=z+r;let s:=d+r
  let m1:=rows 0 old ((flagLine R ms base).rows v)
  let m2:=rows 0 m1 (NativeBinary.zeroRows r z)
  let m3:=rows 0 m2 (NativeBinary.addRows r a z d s true)
  let m4:=rows 0 m3 (NativeBinary.copyRows r d a)
  let m5:=writeRow 0 m4 (NativeBinary.gate b b 0 (fun x _=>x))
  have bounds:a+r≤b:=fits;have zq:b<z:=by dsimp [z];omega
  have zd:z+r≤d:=le_rfl;have ds:d+r≤s:=le_rfl;have fit:a+r≤d:=by omega
  have mark:=flag_line R ms base v old r num sz small oldMask
  have afterZ (j : ℕ) (hj:j<z):m2 j=m1 j:=NativeBinary.map_old r _ _ z _ m1 j hj
  have before (j : ℕ) (hj:j<b):m2 j=old j:=(afterZ _ (hj.trans zq)).trans (mark.2 _ hj)
  have source_:NativeBinary.view m2 a r=BitStream.low r num []:=by
    apply (bit_view ..).mpr;intro i
    exact (before _ (by have:=i.isLt;omega)).trans ((oldMask i).2.trans (character_bit r num i))
  have zeroes:=NativeBinary.zero_value r z m1
  have sum_:=NativeBinary.add_value r a z d s num 0 m2 true fit zd ds source_ zeroes
  have maskView:NativeBinary.view m4 a r=BitStream.low r (num+1) []:=by
    rw [show NativeBinary.view m4 a r=NativeBinary.view m3 d r from NativeBinary.copy_value r d a m3 (Or.inr fit)]
    simpa only [BitStream.digit,if_true,Nat.add_zero] using sum_
  have old3 (j : ℕ) (hj:j<d):m3 j=m2 j:=NativeBinary.add_old r a z d s m2 true fit zd ds _ hj
  have flag:m4 b=decide (num+1=2^r):=(NativeBinary.copy_other r d a b m3 (Or.inr bounds)).trans
    ((old3 b (by omega)).trans ((afterZ b zq).trans mark.1))
  have changed (j : ℕ):m5 j=(if j=0 then m4 b else m4 j):=by
    rw [show m5 j=(if (j:ℤ)=(0:ℕ) then m4 (b:ℕ) else m4 j) by exact NativeBinary.gate_value _ _ _ (j:ℕ) _ _]
    by_cases eq:j=0 <;>simp [eq]
  have high (j : ℕ) (hj:j<b) (ne:j≠0) (other:j<a ∨ a+r≤j):m5 j=old j:=by
    rw [changed,if_neg ne]
    exact (NativeBinary.copy_other r d a j m3 other).trans ((old3 j (by omega)).trans (before j hj))
  have newMask:Mask m5 b a (character r (num+1)):=by
    intro i;have hj:=i.isLt
    refine ⟨by omega,?_⟩
    rw [changed,if_neg (by dsimp [a];omega : a+i.val≠0),character_bit]
    exact (bit_view ..).mp maskView i
  have at0:m5 0=decide (num+1=2^r):=(changed 0).trans (by simpa only [if_pos rfl] using flag)
  simpa only [advanceMask,Family.rows,NativeBinary.gateTemplate,NativeBinary.gate,NativeBinary.zero_template,
    NativeBinary.add_template,NativeBinary.copy_template,Flat.rows_append,rows,Term.plus,Term.eval,Bin.eval,successor,sz] using
    And.intro at0 (And.intro newMask high)

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.incremented

