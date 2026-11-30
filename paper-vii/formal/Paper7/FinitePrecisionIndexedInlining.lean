import Paper7.TruthInlining

/-! Copy a macro into an indexed verifier once. A fresh local address
keeps its value in the most-recent-first numbering, and a reference to
an older external instruction adds the length already copied. -/

namespace Paper7.IndexedInlining
open SharedCircuit TruthComposition
variable {I J:Type} {n m:ℕ}

def old (n m:ℕ) (i:Fin n) : Fin (n+m):=⟨i.val+m,by have:=i.isLt;omega⟩
def fresh (n m:ℕ) (i:Fin m) : Fin (n+m):=⟨i.val,by have:=i.isLt;omega⟩

def linkCount {n:ℕ} : TruthCNF.Gate I n→ℕ
  | .constant _ | .input _=>0
  | .binary _ _ _=>2

theorem links_bound {n:ℕ} (g:TruthCNF.Gate I n) : linkCount g≤2:=by cases g <;> simp [linkCount]

structure Copy (I:Type) (n m:ℕ) where
  body : Program (TruthCNF.Gate I) (n+m)
  visits : ℕ
  links : ℕ

def copy (p:Program (TruthCNF.Gate I) n) (s:J→I⊕Fin n) :
    {m:ℕ}→Program (TruthCNF.Gate J) m→Copy I n m
  | _,.empty=>⟨p,0,0⟩
  | m+1,.push q g=>
    let a:=copy p s q
    let h:=TruthInlining.gate s (old n m) (fresh n m) g
    ⟨.push a.body h,a.visits+1,a.links+linkCount h⟩

def asApp (z:Copy I n m) : Appended I n m:=⟨n+m,z.body,old n m,fresh n m⟩

theorem copied (p:Program (TruthCNF.Gate I) n) (s:J→I⊕Fin n) (q:Program (TruthCNF.Gate J) m) :
    asApp (copy p s q)=TruthInlining.expand p s q := by
  induction q with
  | empty=>
    change Appended.mk _ p _ _=Appended.mk _ p _ _
    congr
    funext i;exact i.elim0
  | @push m q g ih=>
    let pushView (a:Appended I n m) : Appended I n (m+1):=
      ⟨a.length+1,.push a.body (TruthInlining.gate s a.old a.fresh g),
        fun i=>(a.old i).succ,Fin.cases 0 (fun i=>(a.fresh i).succ)⟩
    change _=pushView (TruthInlining.expand p s q)
    rw [←ih]
    change Appended.mk _ (.push _ _) _ _=Appended.mk _ (.push _ _) _ _
    congr
    funext i
    refine Fin.cases ?_ (fun a=>?_) i <;> rfl

theorem work (p:Program (TruthCNF.Gate I) n) (s:J→I⊕Fin n) (q:Program (TruthCNF.Gate J) m) :
    (copy p s q).visits=m ∧ (copy p s q).links≤2*m := by
  induction q with
  | empty=>exact ⟨rfl,le_rfl⟩
  | @push m q g ih=>
    obtain ⟨a,b⟩:=ih
    rw [copy];dsimp only;rw [a]
    have h:=links_bound (TruthInlining.gate s (old n m) (fresh n m) g)
    omega

#print axioms copied
#print axioms work
end Paper7.IndexedInlining
