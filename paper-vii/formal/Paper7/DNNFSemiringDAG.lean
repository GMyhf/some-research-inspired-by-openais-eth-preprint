import Paper7.DNNFLocalTables

/-! One shared local-table block per arithmetic gate. All old addition
and multiplication references address the corresponding old output
gate once, so a shared arithmetic subcomputation is never unfolded. -/

noncomputable section
namespace Paper7.DNNF.Positive
open Local
variable {V R I:Type} [DecidableEq V] [CommSemiring R] {n b:ℕ}

inductive Cell (V R I:Type) where
  | atom (s:Finset V) (f:(s→Bool)→R)
  | op (product:Bool) (child:Bool→I)

structure Program (V R:Type) (n:ℕ) where
  node (i:Fin n) : Cell V R (Fin i.val)
  root : Fin n

def Cell.val (x:V→Bool) (prev:I→R) : Cell V R I→R
  | .atom _ f => f (fun v => x v.val)
  | .op tag c => if tag then prev (c false)*prev (c true) else prev (c false)+prev (c true)

def Cell.carrier (prev:I→Finset V) : Cell V R I→Finset V
  | .atom s _ => s
  | .op _ c => prev (c false)∪prev (c true)

def Cell.leafWidth : Cell V R I→ℕ
  | .atom s _ => s.card
  | .op _ _ => 0

def Program.val (P:Program V R n) (x:V→Bool) (i:Fin n) : R :=
  (P.node i).val x (fun j => P.val x (down i j))
termination_by i.val
decreasing_by exact j.isLt

def Program.scope (P:Program V R n) (i:Fin n) : Finset V :=
  (P.node i).carrier (fun j => P.scope (down i j))
termination_by i.val
decreasing_by exact j.isLt

def Program.Separate (P:Program V R n) := ∀i c,P.node i=.op true c→
  Disjoint (P.scope (down i (c false))) (P.scope (down i (c true)))

def piece : Cell V R I→Object V
  | .atom s f => leaf s f
  | .op _ _ => constant false

def cap (b:ℕ) := 6*2^b
theorem piece_size (C:Cell V R I) (h:C.leafWidth≤b) : (piece C).size≤cap b := by
  cases C with
  | atom s f =>
    have same := leaf_size s f
    have le := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right (by decide : 0<2) (show s.card≤b from h))
    exact (Nat.le_add_right (leaf s f).size 5).trans (same ▸ le)
  | op op c =>
    change 1≤6*2^b
    have := Nat.one_le_two_pow (n := b); omega

theorem piece_decomp (C:Cell V R I) : (piece C).dag.Decomp := by
  cases C with
  | atom s f => exact leaf_decomp s f
  | op op c => exact const_decomp _

abbrev Place (n b:ℕ) := (Fin n×Fin (cap b))⊕Fin n
def code (n b:ℕ) : Place n b≃Fin (n*cap b+n) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

variable (P:Program V R n) (hw:∀i,(P.node i).leafWidth≤b)
def localAddr (i:Fin n) (j:Fin (piece (P.node i)).size) : Place n b :=
  .inl (i,j.castLE (piece_size _ (hw i)))

def cell : Place n b→Gate V (Place n b)
  | .inl (i,k) => if h:k.val<(piece (P.node i)).size then
      ((piece (P.node i)).dag.node ⟨k.val,h⟩).rename (fun j => localAddr P hw i (down ⟨k.val,h⟩ j))
    else .const false
  | .inr i => match P.node i with
    | .atom _ _ => .branch false (fun _ => localAddr P hw i (piece (P.node i)).dag.root)
    | .op op c => .branch op (fun b => .inr (down i (c b)))

theorem local_cell (i:Fin n) (j:Fin (piece (P.node i)).size) :
    cell P hw (localAddr P hw i j)=((piece (P.node i)).dag.node j).rename (fun k => localAddr P hw i (down j k)) := by
  simp only [cell,localAddr,Fin.castLE,dif_pos j.isLt]

theorem earlier (a:Place n b) (op:Bool) (f:Bool→Place n b)
    (eq:cell P hw a=.branch op f) (t:Bool) : ((code n b) (f t)).val<((code n b) a).val := by
  rcases a with ⟨i,k⟩|i
  · by_cases h:k.val<(piece (P.node i)).size
    · have same : localAddr P hw i ⟨k.val,h⟩=.inl (i,k) := rfl
      rw [←same,local_cell] at eq
      cases e:(piece (P.node i)).dag.node ⟨k.val,h⟩ with
      | lit | const => simp [e,Gate.rename] at eq
      | branch tag c =>
        simp only [e,Gate.rename,Gate.branch.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        exact prod_local i (show ((c t).val)<k.val from (c t).isLt)
    · simp only [cell,dif_neg h] at eq; cases eq
  · cases e:P.node i with
    | atom s val =>
      simp only [cell,e,Gate.branch.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      have low := (finProdFinEquiv (i,((piece (P.node i)).dag.root).castLE (piece_size _ (hw i)))).isLt
      exact Nat.lt_of_lt_of_le low (Nat.le_add_right _ i.val)
    | op tag c =>
      simp only [cell,e,Gate.branch.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact Nat.add_lt_add_left (c t).isLt _

def table : GateTable V (Place n b) (n*cap b+n) :=
  ⟨code n b,cell P hw,earlier P hw,.inr P.root⟩

def embed (i:Fin n) : Embedding (piece (P.node i)).dag (table P hw) := ⟨localAddr P hw i,local_cell P hw i⟩

end Paper7.DNNF.Positive

#print axioms Paper7.DNNF.Positive.embed
