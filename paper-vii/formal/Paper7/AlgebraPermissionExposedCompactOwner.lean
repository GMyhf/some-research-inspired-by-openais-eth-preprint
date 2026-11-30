import Paper7.AlgebraPermissionExposedBucketEndpoint
import Paper7.AlgebraPermissionExposedRankState
import Paper7.CircuitLanguageResidueReadback

/-! On the actual signed compact file, the chronological variable
endpoint is recovered from the literal pointer and converted to its
increasing rank among precisely the variables that occur. -/
namespace Paper7.PermissionExposedCompactOwner
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedVariableTest
  PermissionExposedNamedEndpoint PermissionExposedCompactRank PermissionExposedShiftMachine
  WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CircuitLanguages.Preparation ResidueVerdict
open scoped Classical

def row (B M L N X base e x r b:Term d):Family d:=
  let c:=cellT base (next X) x r
  both b (PermissionExposedNamedEndpoint.family false B M L N X e x b) ((Formula.bit c).source (next b))
def family (B M L N X base e r b:Term d):Family d:=
  any X b (row B.up M.up L.up N.up X.up base.up e.up (ResidueSlices.index d) r.up (next b.up))

def which {n:ℕ} (F:CNF (Fin n)) (i:Fin (total F)):ℕ:=rank (live F) (owner F ((numbering F).symm i)).val

theorem computed {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (raw:ℤ→Bool) (known:Known F raw)
    (B M L N X base e r b:Term d) (v:Fin d→ℕ) (i:Fin (total F))
    (bb:B.eval v=width n F.length) (mm:M.eval v=F.length) (ll:L.eval v=(PermissionIndexedFile.write F).length) (nn:X.eval v=n)
    (ee:e.eval v=i.val) (rankBound:r.eval v≤n)
    (ranks:∀x≤n,∀t≤n,raw (spot (base.eval v) (n+1) x t)=decide (t=rank (live F) x))
    (bank:base.eval v+(n+1)*(n+1)≤N.eval v)
    (cap:L.eval v+(F.length+1)*(L.eval v+1)≤N.eval v) (room:L.eval v+4+3*(B.eval v+1)+1+B.eval v≤N.eval v)
    (small:n≤N.eval v) (after:N.eval v≤b.eval v):
    Works (N.eval v) (family B M L N X base e r b) b v raw (decide (r.eval v=which F i)):=by
  let ptr:=(owner F ((numbering F).symm i)).val
  let at_:=fun x:ℕ=>decide (AtName F i.val false x) && decide (r.eval v=rank (live F) x)
  let nextB:=next b.up;let idx:=ResidueSlices.index d
  have each_ (j:ℕ) (hj:j<X.eval v):Works (N.eval v)
      (row B.up M.up L.up N.up X.up base.up e.up idx r.up nextB) nextB (extend v j) raw (at_ j):=by
    let z:=extend v j
    have lv (a:Term d):a.up.eval z=a.eval v:=Term.lifted ..
    have ix:idx.eval z=j:=by simp only [z,idx,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
    have under:j<n:=hj.trans_eq nn
    have out_:N.eval v≤nextB.eval z:=by change N.eval v≤b.up.eval z+1;rw [lv];omega
    have named:=PermissionExposedNamedEndpoint.computed F three raw known false B.up M.up L.up N.up X.up e.up idx nextB z
      ((lv _).trans bb) ((lv _).trans mm) ((lv _).trans ll) ((lv _).trans nn)
      (by simpa only [lv] using cap) (by simpa only [lv] using room) (by rw [lv];exact small) (by rw [lv];exact out_)
    let loc:=cellT base.up (next X.up) idx r.up
    have loc_:loc.eval z=spot (base.eval v) (n+1) j (r.eval v):=by
      rw [show loc=cellT base.up (next X.up) idx r.up from rfl,located,lv,lv,ix]
      change spot _ (X.up.eval z+1) _ _=_;rw [lv,nn]
    have safe:loc.eval z<N.eval v:=by
      rw [loc_];apply LT.lt.trans_le _ bank
      simpa only [spot,Nat.one_mul] using Cuboid.inside (base.eval v) (n+1) 1 (n+1) j 0 (r.eval v) (by omega) (by decide) (by omega)
    have byte:=ResidueVerdict.formula (N.eval v) (.bit loc) (next nextB) z raw safe (by change N.eval v≤nextB.eval z+1;omega)
    apply conjunction (N.eval v) nextB z raw out_
    · simpa only [lv,ix,ee] using named
    · change Works _ ((Formula.bit loc).source _) _ z raw _
      change Works _ _ _ _ _ (raw (loc.eval z)) at byte
      rwa [loc_,ranks _ under.le _ rankBound] at byte
  have batch:=alternatives (N.eval v) X b v raw after _ at_ each_
  have truth:((List.range (X.eval v)).any at_)=decide (r.eval v=which F i):=by
    apply Bool.eq_iff_iff.mpr;rw [List.any_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨j,_,hit⟩
      simp only [at_,Bool.and_eq_true,decide_eq_true_eq] at hit
      obtain ⟨head,end_⟩:=hit
      have xeq:ptr=j:=(PermissionExposedBucketEndpoint.named F i false j).mp head
      exact end_.trans (congrArg (rank (live F)) xeq.symm)
    · intro eq;refine ⟨ptr,List.mem_range.mpr ((owner F ((numbering F).symm i)).isLt.trans_eq nn.symm),?_⟩
      simp only [at_,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨(PermissionExposedBucketEndpoint.named F i false ptr).mpr rfl,eq⟩
  rw [truth] at batch;exact batch

#print axioms computed
end Paper7.PermissionExposedCompactOwner
