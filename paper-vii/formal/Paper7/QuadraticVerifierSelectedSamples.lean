import Paper7.QuadraticVerifierSelectedTape

/-! Actual low-weight queries to the compiled cut-row bit-list evaluator,
with the values cached before coefficient arithmetic. -/

namespace Paper7.QuadraticVerifier.SelectedSamples
open SharedCircuit TruthCNF TruthComposition SelectedCircuit SelectedIndex SelectedInterpolation
open scoped BigOperators
variable {I J : Type} {n w d : ℕ}

def renameProgram (f : I→J) : {n : ℕ}→Program (Gate I) n→Program (Gate J) n
  | _,.empty=>.empty
  | _,.push p g=>.push (renameProgram f p) (SelectedCircuit.rename f g)

theorem renameProgram_value (f : I→J) (p : Program (Gate I) n) (x : J→Bool) :
    (renameProgram f p).run (Gate.value x)=p.run (Gate.value (x∘f)) := by
  induction p with
  | empty=>rfl
  | push p g ih=>simp only [renameProgram,Program.run,rename_value,ih]

def indexedRow (p : Program (Gate (Fin w)) n) (o : Fin n) (c : Fin n→Bool)
    (j : Fin (SelectedIndex.count c+1)) : Circuit (Fin (w+SelectedIndex.count c)) :=
  let r:=row p o c ((output c).symm j)
  ⟨r.length,renameProgram (input c) r.body,r.output⟩

theorem indexedRow_value (p : Program (Gate (Fin w)) n) (o : Fin n) (c : Fin n→Bool)
    (j : Fin (SelectedIndex.count c+1)) (y : X (w+SelectedIndex.count c)) :
    GateRows.bit ((indexedRow p o c j).eval (fun i=>bitEquiv.symm (y i)))=
      SelectedIndex.equation p o c j y := by
  unfold indexedRow Circuit.eval
  rw [renameProgram_value]
  have inputs : (fun i=>bitEquiv.symm (y i)) ∘ input c=
      Sum.elim ((assignment c).symm y).1 ((assignment c).symm y).2 := by
    funext i;cases i <;> rfl
  rw [inputs]
  exact row_eval p o c ((assignment c).symm y).1 ((assignment c).symm y).2 ((output c).symm j)

theorem indexedRow_length (p : Program (Gate (Fin w)) n) (o : Fin n) (c : Fin n→Bool)
    (j : Fin (SelectedIndex.count c+1)) : (indexedRow p o c j).length≤n+2 := row_gates ..

def bits (y : X d) : List.Vector Bool d := List.Vector.ofFn (fun i=>bitEquiv.symm (y i))

def query (p : Program (Gate (Fin w)) n) (o : Fin n) (c : Fin n→Bool)
    (j : Fin (SelectedIndex.count c+1)) (y : X (w+SelectedIndex.count c)) : F×ℕ :=
  let result:=SelectedTape.circuit (indexedRow p o c j) (bits y)
  (GateRows.bit result.1,(w+SelectedIndex.count c)+result.2)

theorem query_value (p : Program (Gate (Fin w)) n) (o : Fin n) (c : Fin n→Bool)
    (j : Fin (SelectedIndex.count c+1)) (y : X (w+SelectedIndex.count c)) :
    (query p o c j y).1=SelectedIndex.equation p o c j y := by
  have hb:(bits y).get=(fun i=>bitEquiv.symm (y i)):=by funext i;simp [bits]
  simp only [query,SelectedTape.circuit_value,hb,indexedRow_value]

def queryBudget (w n t : ℕ) := (w+t)+(n+2)*(w+t+2*(n+2)+6)

theorem query_cost (p : Program (Gate (Fin w)) n) (o : Fin n) (c : Fin n→Bool)
    (j : Fin (SelectedIndex.count c+1)) (y : X (w+SelectedIndex.count c)) :
    (query p o c j y).2≤queryBudget w n (SelectedIndex.count c) := by
  have cap:=SelectedTape.circuit_cost (indexedRow p o c j) (bits y)
  have len:=indexedRow_length p o c j
  have mul:=Nat.mul_le_mul len (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 len) (w+SelectedIndex.count c)) 6)
  exact Nat.add_le_add_left (cap.trans mul) _

def sampled (f : X d→F×ℕ) : Poly d×ℕ :=
  let c:=f 0
  let singles:=Vector.ofFn (fun i=>f (unit i))
  let pairs:=Vector.ofFn (fun i : Fin d=>Vector.ofFn (fun j : Fin d=>
    if i<j then f (unit i+unit j) else (0,0)))
  (poly c.1 (fun i=>(singles[i.val]).1-c.1) (fun i j=>
    if i<j then (pairs[i.val][j.val]).1-(singles[i.val]).1-(singles[j.val]).1+c.1 else 0),
    c.2+(∑i : Fin d,(singles[i.val]).2)+(∑i : Fin d,∑j : Fin d,(pairs[i.val][j.val]).2))

theorem sampled_value (f : X d→F×ℕ) : (sampled f).1=sample (fun y=>(f y).1) := by
  simp only [sampled,sample,Vector.getElem_ofFn]
  congr 1
  funext i j
  by_cases h:i<j <;> simp [h]

theorem sampled_cost (f : X d→F×ℕ) (C : ℕ) (bound : ∀ y,(f y).2≤C) :
    (sampled f).2≤(1+d+d*d)*C := by
  have ones:(∑i : Fin d,(f (unit i)).2)≤d*C:=by
    calc
      _ ≤ ∑_i : Fin d,C:=Finset.sum_le_sum (fun i _=>bound (unit i))
      _ = _:=by simp
  have pairs:(∑i : Fin d,∑j : Fin d,(if i<j then f (unit i+unit j) else (0,0)).2)≤d*(d*C):=by
    calc
      _ ≤ ∑_i : Fin d,∑_j : Fin d,C:=by
        apply Finset.sum_le_sum;intro i _
        apply Finset.sum_le_sum;intro j _
        split_ifs
        · exact bound _
        · exact Nat.zero_le _
      _ = _:=by simp
  have zero:=bound 0
  simp only [sampled,Vector.getElem_ofFn]
  nlinarith

def rows (p : Program (Gate (Fin w)) n) (o : Fin n) (c : Fin n→Bool) :=
  List.ofFn fun j=>(sampled (query p o c j)).1

theorem rows_eq (p : Program (Gate (Fin w)) n) (o : Fin n) (c : Fin n→Bool) :
    rows p o c=SelectedCount.rows p o c := by
  unfold rows SelectedCount.rows
  congr 1
  funext j
  rw [sampled_value]
  congr 1
  funext y;exact query_value p o c j y

def run (p : Program (Gate (Fin w)) n) (o : Fin n) (c : Fin n→Bool) :=
  (RankReduction.reduce (w+SelectedIndex.count c) (rows p o c)).streamValue

theorem exact (p : Program (Gate (Fin w)) n) (o : Fin n) (c : Fin n→Bool)
    (quadratic : SelectedCount.Quadratic p o c) : run p o c=
    (Nat.card {x : Fin w→Bool // p.run (Gate.value x) o=true}:ℤ) := by
  rw [run,rows_eq]
  exact SelectedCount.exact p o c quadratic

def visits (p : Program (Gate (Fin w)) n) (o : Fin n) (c : Fin n→Bool) :=
  ∑j : Fin (SelectedIndex.count c+1),(sampled (query p o c j)).2

theorem visits_bound (p : Program (Gate (Fin w)) n) (o : Fin n) (c : Fin n→Bool) :
    let t:=SelectedIndex.count c
    let D:=w+t
    visits p o c≤(t+1)*(1+D+D*D)*queryBudget w n t := by
  dsimp
  calc
    _ ≤ ∑_j : Fin (SelectedIndex.count c+1),
        (1+(w+SelectedIndex.count c)+(w+SelectedIndex.count c)*(w+SelectedIndex.count c))*
          queryBudget w n (SelectedIndex.count c) :=
      Finset.sum_le_sum (fun j _=>sampled_cost _ _ (query_cost p o c j))
    _ = _:=by simp [mul_assoc]

#print axioms rows_eq
#print axioms exact
#print axioms visits_bound
end Paper7.QuadraticVerifier.SelectedSamples
