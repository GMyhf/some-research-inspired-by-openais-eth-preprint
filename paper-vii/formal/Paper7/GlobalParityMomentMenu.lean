import Paper7.GlobalParityMomentRequest
import Paper7.GlobalParityCoordinates

/-! Each original positive-child permission file supplies its one
moment coordinate. All files can be chosen before any answers, and
the Hankel matrix built from these particular bits has rank exactly
the number of accepting original witnesses. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open GlobalParityBinaryTower GlobalParityCoordinates
open QuadraticVerifier.RankReduction.Tape PermissionFixedPhysicalMap CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical BigOperators Matrix
instance yesFinite (V:Verifier) (x:Input) (n:ℕ):Fintype (yes V x n):=inferInstanceAs (Fintype {w:Fin n→Bool//Witness.verify V x w=true})
def pts (V:Verifier) (x:Input) (n:ℕ) (y:yes V x n):=label y.val
theorem distinct_ (V:Verifier) (x:Input) (n:ℕ) (pos:0<n):Function.Injective (pts V x n):=
  (embedded (level n) n (widths n pos).1).comp Subtype.val_injective
theorem filtered_number (V:Verifier) (r:Probe): counted V r=measured (pts V r.x r.n) (tower (level r.n)).coords r.j r.a:=by
  let Y:=yes V r.x r.n
  let c:=fun w:Fin r.n→Bool=>(tower (level r.n)).coords ((label w)^r.j) r.a
  let A:=fun w:Fin r.n→Bool=>Witness.verify V r.x w
  let e:{w:Fin r.n→Bool//(filter r w && A w)=true}≃{u:Y//c u.val=1}:=
    { toFun:=fun w=>⟨⟨w.val,(Bool.and_eq_true_iff.mp w.property).2⟩,of_decide_eq_true (Bool.and_eq_true_iff.mp w.property).1⟩
      invFun:=fun u=>⟨u.val.val,Bool.and_eq_true_iff.mpr ⟨decide_eq_true u.property,u.val.property⟩⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  apply (Nat.card_congr e).trans
  simp [GlobalParityCoordinates.measured,count_,Nat.card_eq_fintype_card,Fintype.card_subtype,c,pts,Y]
def sample (V:Verifier) (x:Input) (n j:ℕ) (a:Fin (width (level n))):F:=
  (tower (level n)).coords (GlobalParityHankel.moment (pts V x n) j) a
theorem priced_coordinate (V:Verifier) (r:Probe):((counted V r:F))=sample V r.x r.n r.j r.a:=by
  have h:=GlobalParityCoordinates.moment (pts V r.x r.n) (tower (level r.n)).coords r.j
  have done:=congrArg (tower (level r.n)).coords h
  rw [LinearEquiv.apply_symm_apply] at done
  rw [filtered_number];exact congrFun done r.a
theorem menu (V:Verifier):∃file:Probe→Input,Computed requestInput file ∧
    (∀r,GlobalParityWholeRequest.Answers (file r) (sample V r.x r.n r.j r.a).val) ∧
    ∀(x:Input) (n t:ℕ) (_:0<n) (ht:2≤t) (_:Fintype.card (yes V x n)≤t),
    let m:=width (level n)
    (n≤m ∧ m<2*n) ∧
      (Matrix.of (fun i j:Fin t=>(tower (level n)).coords.symm
        (fun a=>sample V x n (⟨i.val+j.val,by have:=i.isLt;have:=j.isLt;omega⟩:Fin (2*t-1)).val a))).rank=Fintype.card (yes V x n):=by
  obtain ⟨file,pr,answers⟩:=requests V
  refine ⟨file,pr,?_,?_⟩
  · intro r;obtain ⟨q,F,sm,th,bytes,alive⟩:=answers r
    refine ⟨q,F,sm,th,bytes,?_⟩;intro pol depth p H dt
    have eq:=congrArg ZMod.val (priced_coordinate V r);rw [ZMod.val_natCast] at eq
    exact (alive pol depth p H dt).trans (eq.trans (Nat.mod_eq_of_lt (ZMod.val_lt _)).symm)
  · intro x n t pos ht limit;refine ⟨widths n pos,?_⟩
    have eq:Matrix.of (fun i j:Fin t=>(tower (level n)).coords.symm (fun a=>sample V x n (i.val+j.val) a))=
        GlobalParityHankel.hankel (pts V x n) t:=by ext i j;exact (tower _).coords.symm_apply_apply _
    rw [eq];exact GlobalParityHankel.recovery _ (distinct_ V x n pos) t limit
#print axioms menu
end Paper7.GlobalParityMoment
end
