import Paper7.GlobalParityPoweredFilter
import Paper7.NativeFamilySubcall
import Paper7.AlgebraPermissionExposedInputFile

/-! One derived witness invokes its original ordinary verifier exactly
once. It uses its real public prefix and original witness bits, apart
from the two independently supplied field vectors used by the filter. -/
noncomputable section
namespace Paper7.GlobalParityJoinedVerifier
open GlobalParityBinaryTower GlobalParityBinaryQuadratic GlobalParityTowerWords GlobalParityTowerPower GlobalParityFieldArithmetic
open QuadraticVerifier.RankReduction.Tape NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def origin (M:Term d):Term d:=M.plus M
def start (M P:Term d):Term d:=(origin M).plus P
def end_ (M P N:Term d):Term d:=(start M P).plus N
def output (M P N:Term d):Term d:=resultAt M (end_ M P N) N
def program (V:Family k) (args:Fin k→Term d) (M P N y:Term d):Family d:=
  let t:=output M P N;let b:=t.plus (.constant 1)
  .seq (filterCode M (.constant 0) M (start M P) N (end_ M P N))
    (.seq (NativeFamilySubcall.code V args (P.plus N) (origin M) b y) (gateTemplate t (b.plus y) t (·&&·)))
def public_ (i:ℕ) (z:(tower i).K) (f:Word i) (pre:List Bool):List Bool:=inputWord i z++dualBits f++pre
theorem available (i:ℕ) (z:(tower i).K) (f:Word i) (pre w:List Bool):
    let real_:=memory (public_ i z f pre++w);let h:=width i
    Holds i 0 real_ z ∧ view real_ h h=dualBits f ∧ view real_ (h+h) (pre++w).length=pre++w ∧
      ∀j:Fin w.length,real_ (h+h+pre.length+j.val:ℕ)=w[j.val]:=by
  let A:=inputWord i z;let b:=dualBits f
  have la:A.length=width i:=List.length_ofFn
  have lb:b.length=width i:=List.length_ofFn
  have eq:public_ i z f pre++w=A++b++pre++w:=rfl
  have block (xs ys zs:List Bool) (decomp:public_ i z f pre++w=xs++ys++zs):
      view (memory (public_ i z f pre++w)) xs.length ys.length=ys:=by rw [decomp];exact PermissionExposedInputFile.at_slice ..
  have z0:=block [] A (b++pre++w) (by rw [eq];simp [List.append_assoc])
  have z1:=block A b (pre++w) (by rw [eq];simp [List.append_assoc])
  have z2:=block (A++b) (pre++w) [] (by rw [eq];simp [List.append_assoc])
  have z3:=block (A++b++pre) w [] (by rw [eq];simp)
  simp only [List.length_append,la,lb,List.length_nil] at z0 z1 z2 z3
  refine ⟨z0,z1,by simpa only [List.length_append] using z2,?_⟩;intro j
  apply view_field _ _ _ (fun k:Fin w.length=>w[k.val]) _ j
  simpa only [List.ofFn_getElem] using z3
theorem original (V:Family k) (args:Fin k→Term d) (M P N y:Term d) (v:Fin d→ℕ) (i:ℕ)
    (z:(tower i).K) (f:Word i) (pre w:List Bool) (size:M.eval v=width i) (pub:P.eval v=pre.length) (num:N.eval v=w.length):
    let xs:=public_ i z f pre++w;let accept:=rows 0 (memory (pre++w)) (V.rows (Family.Window.args args v)) (y.eval v)
    rows 0 (memory xs) ((program V args M P N y).rows v) ((output M P N).eval v)=
      (bit (dual i f (z^exponent w.reverse)) && accept):=by
  let m:=memory (public_ i z f pre++w);let src:=start M P;let B:=end_ M P N;let out:=output M P N
  let b:=out.plus (.constant 1);let A:=origin M;let W:=P.plus N
  let one:=filterCode M (.constant 0) M src N B
  let two:=NativeFamilySubcall.code V args W A b y
  let m1:=rows 0 m (one.rows v);let m2:=rows 0 m1 (two.rows v)
  have av:A.eval v=width i+width i:=by change M.eval v+M.eval v=_;rw [size]
  have sv:src.eval v=width i+width i+pre.length:=by change A.eval v+P.eval v=_;rw [av,pub]
  have bv:B.eval v=width i+width i+pre.length+w.length:=by change src.eval v+N.eval v=_;rw [sv,num]
  have wl:W.eval v=(pre++w).length:=by change P.eval v+N.eval v=_;rw [List.length_append,pub,num]
  have cap:B.eval v≤out.eval v:=by
    change B.eval v≤(slot (afterTable B M) M N).eval v+M.eval v
    have first:B.eval v≤(afterTable B M).eval v:=by rw [room];change B.eval v≤B.eval v+_;omega
    exact first.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  obtain ⟨field,dual_,both,words⟩:=available i z f pre w
  obtain ⟨old,mark⟩:=filtered i M (.constant 0) M src N B v m size z f w num (by change 0+width i≤_;omega)
    (by omega) (by omega) field (size ▸ dual_) (by rw [sv];exact words)
  have safe:A.eval v+W.eval v≤B.eval v:=by rw [av,wl,bv,List.length_append];omega
  have init:view m1 (A.eval v) (W.eval v)=pre++w:=(below_view m m1 _ _ _ old safe).trans (by rw [av,wl];exact both)
  have fb:b.eval v=out.eval v+1:=rfl
  have call:=NativeFamilySubcall.value V args W A b y v m1 (pre++w) wl (safe.trans (cap.trans (Nat.le_succ _))) init
  have saved:m2 (out.eval v)=bit (dual i f (z^exponent w.reverse)):=(call.1 _ (by omega)).trans mark
  have verdict:=call.2 (y.eval v) (NativeFamilySubcall.live_bound V args W y v)
  have final_:=(CircuitLanguages.Preparation.ResidueVerdict.singleton out (b.plus y) out (·&&·) v m2).1
  simp only [program,Family.rows,rows_append];exact final_.trans (congrArg₂ (·&&·) saved verdict)
#print axioms original
end Paper7.GlobalParityJoinedVerifier
end
