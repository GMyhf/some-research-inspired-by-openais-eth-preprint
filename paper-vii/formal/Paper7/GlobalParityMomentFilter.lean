import Paper7.GlobalParityMomentWords
import Paper7.GlobalParityJoinedVerifier

/-! The original private witness is used both as the field base and as
the witness for a single actual ordinary verifier call. The moment
exponent and its coordinate mask are public bytes. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open GlobalParityBinaryTower GlobalParityTowerWords GlobalParityTowerPower GlobalParityFieldArithmetic
open GlobalParityRawSamples QuadraticVerifier.RankReduction.Tape NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def payload (i:ℕ) (j:Fin (width i)) (exp pre:List Bool):=dualBits (mask i j)++exp++pre
def originalAt (M E:Term k):=M.plus E
def baseAt (M E P:Term k):=(originalAt M E).plus P
def scratchAt (M E P:Term k):=(baseAt M E P).plus M
def momentAt (M E P:Term k):=resultAt M (scratchAt M E P) E
def singleCode (V:Family h) (args:Fin h→Term k) (M E P N y:Term k):Family k:=
  let B:=scratchAt M E P;let out:=momentAt M E P;let fresh:=out.plus (.constant 1)
  .seq (filterCode M (baseAt M E P) (.constant 0) M E B)
    (.seq (NativeFamilySubcall.code V args (P.plus N) (originalAt M E) fresh y)
      (gateTemplate out (fresh.plus y) out (·&&·)))
theorem fields (i:ℕ) (j:Fin (width i)) (bs pre w:List Bool):
    let m:=memory (payload i j bs pre++w);let h:=width i
    view m 0 h=dualBits (mask i j) ∧
      (∀a:Fin bs.length,m (h+a.val:ℕ)=bs[a.val]) ∧
      view m (h+bs.length) (pre++w).length=pre++w ∧
      Holds i (h+bs.length+pre.length) m (element i w):=by
  let f:=dualBits (mask i j);let h:=width i;let m:=memory (payload i j bs pre++w)
  have lf:f.length=h:=List.length_ofFn
  have source:payload i j bs pre++w=f++bs++pre++w:=rfl
  have get_ (xs ys zs:List Bool) (mem:payload i j bs pre++w=xs++ys++zs):
     view m xs.length ys.length=ys:=by dsimp only [m];rw [mem];exact PermissionExposedInputFile.at_slice .. 
  have left:=get_ [] f (bs++pre++w) (by rw [source];simp [List.append_assoc])
  have ex:=get_ f bs (pre++w) (by rw [source];simp [List.append_assoc])
  have both:=get_ (f++bs) (pre++w) [] (by rw [source];simp)
  have field:=attached i (payload i j bs pre) w
  have full:(payload i j bs pre).length=h+bs.length+pre.length:=by change (f++bs++pre).length=_;simp [lf,Nat.add_assoc]
  rw [full] at field
  refine ⟨by simpa only [List.length_nil,lf] using left,?_,by simpa only [List.length_append,lf] using both,field⟩
  intro a;apply view_field m h bs.length (fun k:Fin bs.length=>bs[k.val]) _ a
  simpa only [List.ofFn_getElem,lf] using ex
theorem single (V:Family h) (args:Fin h→Term k) (M E P N y:Term k) (v:Fin k→ℕ) (i:ℕ) (j:Fin (width i))
    (bs pre w:List Bool) (size:M.eval v=width i) (num:E.eval v=bs.length) (pub:P.eval v=pre.length)
    (private_:N.eval v=w.length) (fit:w.length≤width i):
    let m:=memory (payload i j bs pre++w)
    let original:=rows 0 (memory (pre++w)) (V.rows (Family.Window.args args v)) (y.eval v)
    rows 0 m ((singleCode V args M E P N y).rows v) ((momentAt M E P).eval v)=
      (bit ((tower i).coords ((element i w)^exponent bs.reverse) j) && original):=by
  let m:=memory (payload i j bs pre++w);let A:=originalAt M E;let Z:=baseAt M E P;let B:=scratchAt M E P
  let out:=momentAt M E P;let fresh:=out.plus (.constant 1);let W:=P.plus N
  let F:=filterCode M Z (.constant 0) M E B
  let call_:=NativeFamilySubcall.code V args W A fresh y
  let m1:=rows 0 m (F.rows v);let m2:=rows 0 m1 (call_.rows v)
  have av:A.eval v=width i+bs.length:=by change M.eval v+E.eval v=_;rw [size,num]
  have zv:Z.eval v=width i+bs.length+pre.length:=by change A.eval v+P.eval v=_;rw [av,pub]
  have bv:B.eval v=width i+bs.length+pre.length+width i:=by change Z.eval v+M.eval v=_;rw [zv,size]
  have wl:W.eval v=(pre++w).length:=by change P.eval v+N.eval v=_;rw [pub,private_,List.length_append]
  have cap:B.eval v≤out.eval v:=by
    change B.eval v≤(slot (afterTable B M) M E).eval v+M.eval v
    have first:B.eval v≤(afterTable B M).eval v:=by rw [room];exact Nat.le_add_right ..
    exact first.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  obtain ⟨flag,exp_,both,field⟩:=fields i j bs pre w
  obtain ⟨old,mark⟩:=filtered i M Z (.constant 0) M E B v m size (element i w) (mask i j) bs num
    (by omega) (by change 0+width i≤_;omega) (by omega) (zv ▸ field) flag (by rw [size];exact exp_)
  have safe:A.eval v+W.eval v≤B.eval v:=by rw [av,wl,bv,List.length_append];omega
  have init:view m1 (A.eval v) (W.eval v)=pre++w:=(below_view m m1 _ _ _ old safe).trans (by rw [av,wl];exact both)
  have fb:fresh.eval v=out.eval v+1:=rfl
  have call:=NativeFamilySubcall.value V args W A fresh y v m1 (pre++w) wl (safe.trans (cap.trans (Nat.le_succ _))) init
  have saved:m2 (out.eval v)=bit (dual i (mask i j) ((element i w)^exponent bs.reverse)):=(call.1 _ (by omega)).trans mark
  have verdict:=call.2 (y.eval v) (NativeFamilySubcall.live_bound V args W y v)
  have final_:=(CircuitLanguages.Preparation.ResidueVerdict.singleton out (fresh.plus y) out (·&&·) v m2).1
  rw [coordinate] at saved
  simp only [singleCode,Family.rows,rows_append];exact final_.trans (congrArg₂ (·&&·) saved verdict)
#print axioms single
end Paper7.GlobalParityMoment
end
