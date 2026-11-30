import Paper7.GlobalParityFieldDot

/-! The chronological loop emits every coordinate of the field product
to a contiguous output block. Its initial data and its table remain
available to the next field operation. -/
noncomputable section
namespace Paper7.GlobalParityFieldArithmetic
open GlobalParityBinaryTower GlobalParityBinaryQuadratic GlobalParityTowerStructure GlobalParityFieldMachine
open PermissionModulusPredicate PermissionModulusTest PermissionExposedGrid4 QuadraticVerifier.RankReduction.Tape
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages.Preparation
def writeAll (N d:Term k) (p:Test (k+1)):Family k:=.each N (p.program (d.up.plus PermissionModulusTest.index))
theorem written (N d:Term k) (p:Test (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool) (f:ℕ→Bool)
    (one:∀j<N.eval v,PermissionModulusTest.Correct p (extend v j) (d.eval v) m (f j)):
    let out:=rows 0 m ((writeAll N d p).rows v)
    (∀i:ℕ,i<d.eval v→ out i=m i) ∧ ∀j<N.eval v,out (d.eval v+j:ℕ)=f j:=by
  let code:=fun j=>((p.program (d.up.plus PermissionModulusTest.index)).rows (extend v j))
  have all_ (t:ℕ) (h:t≤N.eval v):
      let out:=rows 0 m ((List.range t).flatMap code)
      (∀i:ℕ,i<d.eval v→ out i=m i) ∧ ∀j<t,out (d.eval v+j:ℕ)=f j:=by
    induction t with
    | zero=>exact ⟨fun _ _=>rfl,fun _ ht=>False.elim (by omega)⟩
    | succ t ih=>
      let m1:=rows 0 m ((List.range t).flatMap code)
      have prev:=ih (by omega)
      have site:(d.up.plus PermissionModulusTest.index).eval (extend v t)=d.eval v+t:=by
        change d.up.eval (extend v t)+PermissionModulusTest.index.eval (extend v t)=_;rw [Term.lifted,idx]
      have local_:=one t (by omega)
      obtain ⟨bit,old⟩:=p.exec (d.up.plus PermissionModulusTest.index) (extend v t) m (d.eval v) (by rw [site];omega)
        local_.1 m1 prev.1
      rw [site] at bit old;simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
      refine ⟨fun i hi=>(old i (by omega)).trans (prev.1 i hi),?_⟩;intro j hj
      by_cases eq:j=t
      · subst j;exact bit.trans local_.2
      · exact (old _ (by omega)).trans (prev.2 j (by omega))
  exact all_ (N.eval v) le_rfl
def multiply (B M A D dest:Term k):Family k:=writeAll M dest
  (cell B.up M.up A.up D.up PermissionModulusTest.index)
def inputWord (i:ℕ) (x:(tower i).K):List Bool:=List.ofFn (fun j=>bit ((tower i).coords x j))
theorem multiplied (i:ℕ) (B M A D dest:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (size:M.eval v=width i)
    (x y:(tower i).K)
    (px:∀a:Fin (width i),A.eval v+a.val<dest.eval v ∧ m (A.eval v+a.val:ℕ)=bit ((tower i).coords x a))
    (py:∀a:Fin (width i),D.eval v+a.val<dest.eval v ∧ m (D.eval v+a.val:ℕ)=bit ((tower i).coords y a))
    (tab:∀a b c:Fin (width i),PermissionExposedGrid4.index (B.eval v) (width i) (width i) (width i) (width i) a b c<dest.eval v ∧
      m (PermissionExposedGrid4.index (B.eval v) (width i) (width i) (width i) (width i) a b c:ℕ)=bit (triple (tower i) a b c)):
    let out:=rows 0 m ((multiply B M A D dest).rows v)
    (∀j:ℕ,j<dest.eval v→ out j=m j) ∧ view out (dest.eval v) (width i)=inputWord i (x*y):=by
  let f:=fun j:ℕ=>if h:j<width i then bit ((tower i).coords (x*y) ⟨j,h⟩) else false
  have code:=written M dest (cell B.up M.up A.up D.up PermissionModulusTest.index) v m f (by
    intro j hj;let z:Fin (width i):=⟨j,size ▸ hj⟩
    have theorem_:=true_cell i B.up M.up A.up D.up PermissionModulusTest.index (extend v j) (dest.eval v) m
      ((Term.lifted M v j).trans size) z (idx v j) x y
      (by simpa only [Term.lifted] using px) (by simpa only [Term.lifted] using py) (by simpa only [Term.lifted] using tab)
    exact (show f j=bit ((tower i).coords (x*y) z) from dif_pos z.isLt) ▸ theorem_)
  refine ⟨code.1,?_⟩;rw [view_ofFn,inputWord];apply congrArg List.ofFn;funext j
  exact (code.2 j.val (size.symm ▸ j.isLt)).trans (dif_pos j.isLt)
#print axioms multiplied
end Paper7.GlobalParityFieldArithmetic
end
