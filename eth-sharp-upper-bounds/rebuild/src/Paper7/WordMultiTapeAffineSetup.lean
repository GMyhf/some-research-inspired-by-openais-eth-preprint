import Paper7.WordMultiTapeAffineOperands

/-! The fixed list of affine arguments is evaluated by ordinary counter
operations. Old local registers need not be blank. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call

def loadPrefix (args : Fin h→Expr k) : (n : ℕ)→n≤h→Stmt Z (k+h+1)
  | 0,_=>.skip
  | n+1,hn=>.seq (loadPrefix args n (by omega)) (load ⟨n,hn⟩ (args ⟨n,hn⟩))

def partially (p : Fin k→ℕ) (args : Fin h→Expr k) (s : Store Z h) (n : ℕ) : Store Z h:=
  ⟨fun i=>if i.val<n then (args i).value p else s.reg i,s.out⟩

def loadedStore (p : Fin k→ℕ) (args : Fin h→Expr k) (out : List Z) : Store Z h:=
  ⟨fun i=>(args i).value p,out⟩

def setup (args : Fin h→Expr k) : Stmt Z (k+h+1):=loadPrefix args h le_rfl
def perArgument (B W : ℕ):=2*B+W+3+W*(7*B+2)
def setupBudget (h B W : ℕ):=1+h*perArgument B W

theorem setup_run (p : Fin k→ℕ) (args : Fin h→Expr k) (s : Store Z h) (B W : ℕ)
    (inputs : ∀i,p i≤B) (locals : ∀i,s.reg i≤B) (shape : ∀i,(args i).offset≤W ∧ (args i).terms.length≤W) :
    ∃t,t≤setupBudget h B W ∧ Does (setup args) (pack p s) t (pack p (loadedStore p args s.out)) := by
  have frames (n : ℕ) (hn : n≤h) : ∃t,t≤setupBudget n B W ∧
      Does (loadPrefix args n hn) (pack p s) t (pack p (partially p args s n)):=by
    induction n with
    | zero=>
      have eq : partially p args s 0=s:=by cases s;simp [partially]
      exact ⟨1,by simp [setupBudget],eq.symm ▸ Does.skip _⟩
    | succ n ih=>
      let j:Fin h:=⟨n,hn⟩
      let S:=partially p args s n
      obtain ⟨t,ht,A⟩:=ih (by omega)
      have before : S.reg j=s.reg j:=by simp [S,partially,j]
      have B_:=loaded p S j (args j)
      have next : S.set j ((args j).value p)=partially p args s (n+1):=by
        ext i
        · by_cases eq : i=j
          · subst i;simp [S,partially,j,Store.set,update]
          · have d : i.val≠n:=fun e=>eq (Fin.ext e)
            by_cases lo : i.val<n
            · simp [S,partially,Store.set,update,eq,lo,show i.val<n+1 from by omega]
            · simp [S,partially,Store.set,update,eq,lo,show ¬i.val<n+1 from by omega]
        · rfl
      rw [next] at B_
      have price:=load_bound p (args j) (S.reg j) B inputs (before ▸ locals j)
      have sh:=shape j
      have term:=(Nat.mul_le_mul_right (7*B+2) sh.2)
      have fee : loadCost p (S.reg j) (args j)≤perArgument B W:=by unfold feeBound at price;unfold perArgument;omega
      refine ⟨_,?_,Does.seq A B_⟩
      unfold setupBudget at *
      rw [Nat.succ_mul];omega
  obtain ⟨t,ht,H⟩:=frames h le_rfl
  have done_ : partially p args s h=loadedStore p args s.out:=by
    ext i
    · simp [partially,loadedStore]
    · rfl
  rw [done_] at H
  exact ⟨t,ht,H⟩

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call.setup_run
