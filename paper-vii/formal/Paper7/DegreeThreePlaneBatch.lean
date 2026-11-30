import Paper7.DegreeThreePlaneNumericProgram

/-! Measured source for a whole wire insertion: the current graph, its
two actual boundary slots, and the selected old crossbars in traversal
order. All k splits and k+1 ladder instructions receive explicit valid
bare addresses and can be run by the common physical interpreter. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Physical
open NativeDfsControl NativeDfsControl.Files
structure Batch where
  G:PhysicalGraph
  k:ℕ
  a:Fin G.M
  b:Fin G.M
  distinct:a≠b
  tracks:Fin k→Fin G.M

theorem valid_mono (op:Op) {m n:ℕ} (le_:m≤n) (h:op.valid m):op.valid n:=by
  cases op <;>simp only [Op.valid] at h ⊢ <;>omega
theorem all_safe (m n d:ℕ) (f:Fin n→Op) (v:∀j,(f j).valid m) (g:∀j,(f j).growth=d)
    (tail:List Op) (safe_:safe (m+d*n) tail):safe m (List.ofFn f++tail):=by
  induction n generalizing m with
  | zero=>simpa only [List.ofFn_zero,List.nil_append,Nat.mul_zero,Nat.add_zero] using safe_
  | succ n ih=>
    rw [List.ofFn_succ,List.cons_append]
    refine ⟨v 0,?_⟩;rw [g 0]
    apply ih (m+d) (fun j=>f j.succ) (fun j=>valid_mono _ (Nat.le_add_right ..) (v j.succ)) (fun j=>g j.succ)
    have eq:m+d+d*n=m+d*(n+1):=by ring
    exact eq.symm ▸ safe_

namespace Batch
def raw (p:Batch):Word:=pair p.G.raw (pair (tally p.a.val)
  (pair (tally p.b.val) (pair (tally p.k) (PhysicalBank.raw p.tracks))))
def first (p:Batch) (i:Fin (p.k+1)):ℕ:=if i.val=0 then p.a.val else p.G.M+4*(i.val-1)+2
def last_ (p:Batch) (i:Fin (p.k+1)):ℕ:=if i.val=p.k then p.b.val else p.G.M+4*i.val+1
def splitOps (p:Batch):List Op:=List.ofFn (fun i=>.single (p.tracks i).val)
def linkOps (p:Batch):List Op:=List.ofFn (fun i=>.link (p.first i) (p.last_ i))
def ops (p:Batch):List Op:=p.splitOps++p.linkOps
theorem in_range (p:Batch) (i:Fin (p.k+1)):
    (Op.link (p.first i) (p.last_ i)).valid (p.G.M+4*p.k):=by
  have v:=i.isLt;have a:=p.a.isLt;have b:=p.b.isLt;have ne:p.a.val≠p.b.val:=fun h=>p.distinct (Fin.ext h)
  unfold Op.valid first last_;split_ifs <;>omega
theorem safe_ (p:Batch):safe p.G.M p.ops:=by
  apply all_safe p.G.M p.k 4 (fun i=>.single (p.tracks i).val) (fun i=>(p.tracks i).isLt) (fun _=>rfl)
  have h:=all_safe (p.G.M+4*p.k) (p.k+1) 14 (fun i=>.link (p.first i) (p.last_ i))
    (p.in_range) (fun _=>rfl) [] True.intro
  simpa only [List.append_nil] using h
def source (p:Batch):Source:=⟨p.G,p.ops,p.safe_⟩
end Batch
end Paper7.DegreeThreeHamiltonian.PlaneCross.Physical
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Physical.Batch.safe_
