import Paper7.WordMultiTapeMachine

/-! A finite tape window contains data bits and one head indicator per
cell. Read-head gathering and head/data updates are ordinary Boolean
gates with an explicit bound for each row of the computation tableau. -/
namespace Paper7.WordSimulation.MultiTape
open DNNF.OrdinaryFile.Writer
variable {q k B N : ℕ}

abbrev Window (q k B N : ℕ) := Fin q ⊕ ((Fin k×Fin N) ⊕ ((Fin k×Fin N)×Fin B))

def windowCode (q k B N : ℕ) : Window q k B N ≃ Fin (q+(k*N+(k*N)*B)) :=
  ((Equiv.refl _).sumCongr ((finProdFinEquiv.sumCongr
    ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv

def position (o : ℤ) (i : Fin N) : ℤ := o+i.val

def pins (o : ℤ) (C : Config q k B) : Window q k B N→Bool
  | .inl i => C.register i
  | .inr (.inl (j,i)) => decide (C.head j=position o i)
  | .inr (.inr ((j,i),h)) => C.tape j (position o i) h

def Visible (o : ℤ) (N : ℕ) (C : Config q k B) := ∀ j,∃i : Fin N,C.head j=position o i

def gather {N : ℕ} (j : Fin k) (h : Fin B) : Block (Window q k B N) Unit :=
  anyG (fun i=>.binary (· && ·) (.inr (.inl (j,i))) (.inr (.inr ((j,i),h)))) (List.finRange N)

theorem gather_value (o : ℤ) (C : Config q k B) (vis : Visible o N C) (j : Fin k) (h : Fin B) :
    (gather (N := N) j h).run (pins o C) ()=C.tape j (C.head j) h := by
  apply Bool.eq_iff_iff.mpr
  simp only [gather,anyG_run,List.any_eq_true,List.mem_finRange,true_and,Block.run,pins,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,eq,bit⟩
    exact eq ▸ bit
  · intro bit
    obtain ⟨i,eq⟩ := vis j
    exact ⟨i,eq,eq ▸ bit⟩

theorem gather_price (j : Fin k) (h : Fin B) :
    (gather (q := q) (N := N) j h).gates = N*2+1 := by
  rw [gather,anyG_cost _ _ 1 (fun _=>rfl),List.length_finRange]

def readBlock (q k B N : ℕ) : Block (Window q k B N) (Query q k B) :=
  .fork (.wire Sum.inl) ((Block.vector (k*B) (fun i=>
    let p := finProdFinEquiv.symm i
    gather p.1 p.2)).project finProdFinEquiv)

theorem readBlock_value (o : ℤ) (C : Config q k B) (vis : Visible o N C) :
    (readBlock q k B N).run (pins o C)=read C := by
  funext z
  cases z with
  | inl => rfl
  | inr p =>
    change ((Block.vector _ _).run (pins o C) (finProdFinEquiv p))=_
    rw [Block.run_vector]
    simp only [Equiv.symm_apply_apply]
    exact gather_value o C vis p.1 p.2

theorem readBlock_price (q k B N : ℕ) : (readBlock q k B N).gates=(k*B)*(N*2+1) := by
  simp [readBlock,Block.gates,gather_price]

abbrev Stage (q k B N : ℕ) := Window q k B N ⊕ Answer q k B

def arrive (j : Fin k) (i : Fin N) : Block (Stage q k B N) Unit :=
  anyG (fun a : Fin (N*3)=>
    let p : Fin N×Fin 3 := finProdFinEquiv.symm a
    if (p.1.val : ℤ)+displacement p.2=i.val then
      .binary (· && ·) (.inl (.inr (.inl (j,p.1)))) (.inr (.inr (j,p.2)))
    else .constant false) (List.finRange (N*3))

theorem arrive_price (j : Fin k) (i : Fin N) : (arrive (q := q) (B := B) j i).gates = (N*3)*2+1 := by
  rw [arrive,anyG_cost _ _ 1 (fun a=>by dsimp only; split <;> rfl),List.length_finRange]

theorem arrive_value (o : ℤ) (C : Config q k B) (vis : Visible o N C) (a : Action q k B)
    (j : Fin k) (i : Fin N) :
    (arrive j i).run (Sum.elim (pins o C) (actionBits a)) () = decide (C.head j+displacement (a.move j)=position o i) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [arrive,anyG_run,List.any_eq_true,List.mem_finRange,true_and]
  constructor
  · rintro ⟨h,hb⟩
    obtain ⟨⟨p,d⟩,rfl⟩ := (finProdFinEquiv (m := N) (n := 3)).surjective h
    simp only [Equiv.symm_apply_apply] at hb
    split at hb
    next motion =>
      change (decide (C.head j=position o p) && decide (a.move j=d))=true at hb
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
      obtain ⟨pos,dir⟩ := hb
      rw [dir,pos]
      dsimp [position]
      omega
    · exact Bool.noConfusion hb
  · intro yes
    obtain ⟨p,hp⟩ := vis j
    refine ⟨finProdFinEquiv (p,a.move j),?_⟩
    simp only [Equiv.symm_apply_apply]
    have eq : (p.val : ℤ)+displacement (a.move j)=i.val := by dsimp [position] at yes hp;omega
    simp only [if_pos eq,Block.run,Sum.elim_inl,Sum.elim_inr,pins,actionBits,hp,decide_true,Bool.and_self]

def changeCell : Window q k B N→Block (Stage q k B N) Unit
  | .inl i => .input (.inr (.inl (.inl i)))
  | .inr (.inl (j,i)) => arrive j i
  | .inr (.inr ((j,i),h)) => .mux (.inl (.inr (.inl (j,i)))) (.inr (.inl (.inr (j,h)))) (.inl (.inr (.inr ((j,i),h))))

def updateBlock (q k B N : ℕ) : Block (Stage q k B N) (Window q k B N) :=
  (Block.vector _ (fun z=>changeCell ((windowCode q k B N).symm z))).project (windowCode q k B N)

theorem update_value (o : ℤ) (C : Config q k B) (vis : Visible o N C) (a : Action q k B) :
    (updateBlock q k B N).run (Sum.elim (pins o C) (actionBits a))=pins o (applyAction a C) := by
  funext z
  simp only [updateBlock,Block.run_project,Block.run_vector,Equiv.symm_apply_apply]
  rcases z with i|⟨j,i⟩|⟨⟨j,i⟩,h⟩
  · rfl
  · exact arrive_value o C vis a j i
  · simp [changeCell,pins,actionBits,applyAction,eq_comm]

theorem update_price (q k B N : ℕ) : (updateBlock q k B N).gates≤(q+(k*N+(k*N)*B))*(6*N+3) := by
  simp only [updateBlock,Block.gates_project,Block.gates_vector]
  calc
    _ ≤ ∑ _i : Fin (q+(k*N+(k*N)*B)), (6*N+3) := by
      apply Finset.sum_le_sum
      intro i _
      rcases (windowCode q k B N).symm i with i|⟨j,i⟩|⟨⟨j,i⟩,h⟩ <;> simp [changeCell,arrive_price]
      omega
    _ = _ := by simp

def stepBlock (M : Machine q k B) (N : ℕ) : Block (Window q k B N) (Window q k B N) :=
  ((readBlock q k B N).seq (lookup M)).thread (updateBlock q k B N)

theorem step_value (M : Machine q k B) (o : ℤ) (C : Config q k B) (vis : Visible o N C) :
    (stepBlock M N).run (pins o C)=pins o (step M C) := by
  simp only [stepBlock,Block.run_thread,Block.run,readBlock_value o C vis,lookup_value]
  exact update_value o C vis _ 

def stepPrice (q k B N : ℕ) := (k*B)*(N*2+1)+transitionPrice q k B+(q+(k*N+(k*N)*B))*(6*N+3)

theorem step_price (M : Machine q k B) (N : ℕ) : (stepBlock M N).gates≤stepPrice q k B N := by
  simp only [stepBlock,Block.gates_thread,Block.gates,readBlock_price,stepPrice]
  exact Nat.add_le_add (Nat.add_le_add_left (lookup_price M) _) (update_price ..)

end Paper7.WordSimulation.MultiTape
#print axioms Paper7.WordSimulation.MultiTape.step_value
#print axioms Paper7.WordSimulation.MultiTape.step_price
