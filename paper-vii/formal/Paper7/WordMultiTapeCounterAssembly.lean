import Paper7.WordMultiTapeCounterControl

/-! Assembly of closed structured counter programs into the fixed table.
Every reachable label is within the statically allocated code interval.
The ordinary machine identity is independent of its data and run time. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt
open DNNF.OrdinaryFile.Writer

def fetch (idx : ℕ→Q) : Stmt Z k→ℕ→ℕ→ℕ→Instr Q Z k
  | .skip,_,r,_=>.jump (idx r)
  | .inc i,_,r,_=>.inc i (idx r)
  | .dec i,_,r,_=>.dec i (idx r)
  | .emit x,_,r,_=>.emit x (idx r)
  | .seq a b,p,r,j=>if j<a.size then fetch idx a p (p+a.size) j else fetch idx b (p+a.size) r (j-a.size)
  | .cond i a b,p,r,j=>if j=0 then .ifZero i (idx (p+1)) (idx (p+1+a.size)) else
      if j≤a.size then fetch idx a (p+1) r (j-1) else fetch idx b (p+1+a.size) r (j-(1+a.size))
  | .loop i a,p,r,j=>if j=0 then .ifZero i (idx r) (idx (p+1)) else fetch idx a (p+1) p (j-1)

theorem located (P : Program Q Z k) (idx : ℕ→Q) (c : Stmt Z k) (p r : ℕ)
    (cells : ∀j,j<c.size→P (idx (p+j))=fetch idx c p r j) : Installed P idx c p r := by
  induction c generalizing p r with
  | skip|inc|dec|emit=>exact cells 0 (by simp [size])
  | seq a b ia ib=>
    constructor
    · apply ia;intro j low
      have h:=cells j (by simp only [size];omega)
      simpa only [fetch,if_pos low] using h
    · apply ib;intro j low
      have h:=cells (a.size+j) (by simp only [size];omega)
      simpa only [fetch,show ¬a.size+j<a.size by omega,if_false,Nat.add_sub_cancel_left,Nat.add_assoc] using h
  | cond i a b ia ib=>
    refine ⟨cells 0 (by simp only [size];omega),?_,?_⟩
    · apply ia;intro j low
      have h:=cells (1+j) (by simp only [size];omega)
      simpa only [fetch,show 1+j≠0 by omega,if_false,show 1+j≤a.size by omega,if_true,Nat.add_sub_cancel_left,Nat.add_assoc] using h
    · apply ib;intro j low
      have h:=cells (1+a.size+j) (by simp only [size];omega)
      rw [fetch,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left] at h
      simpa only [Nat.add_assoc] using h
  | loop i a ia=>
    refine ⟨cells 0 (by simp only [size];omega),?_⟩
    apply ia;intro j low
    have h:=cells (1+j) (by simp only [size];omega)
    simpa only [fetch,show 1+j≠0 by omega,if_false,Nat.add_sub_cancel_left,Nat.add_assoc] using h

def label (c : Stmt Z k) (n : ℕ) : Fin (2^(c.size+1)) := Fin.ofNat _ n

def stream (c : Stmt Z k) : Program (Fin (2^(c.size+1))) Z k :=
  fun p=>if p.val<c.size then fetch (label c) c 0 c.size p.val else .halt

theorem inside (c : Stmt Z k) (j : ℕ) (h : j≤c.size) : (label c j).val=j := by
  have cap : c.size+1<2^(c.size+1):=Nat.lt_two_pow_self
  exact Nat.mod_eq_of_lt (by omega)

theorem assembled (c : Stmt Z k) : Installed (stream c) (label c) c 0 c.size := by
  apply located
  intro j hj
  simp only [Nat.zero_add,stream,inside c j hj.le,if_pos hj]

theorem exit_op (c : Stmt Z k) : stream c (label c c.size)=.halt := by simp [stream,inside]

def control (q : ℕ) : Streaming.Alphabet (Fin (2^q)) q where
  put p:=bits (BitVec.ofFin p : BitVec q)
  get f:=(bitWord f).toFin
  exact p:=by simp [bitWord_bits]

def target (c : Stmt Z k) (digits : Z→Fin (b+1)→Bool) (blank : Z) : Compiler (Fin (2^(c.size+1))) Z (c.size+1) b :=
  ⟨control _,digits,blank⟩

theorem ordinary {c : Stmt Z k} {s t : Store Z k} (digits : Z→Fin (b+1)→Bool) (blank : Z)
    (h : Does c s n t) :
    let A:=target c digits blank
    let P:=stream c
    let C:=run (machine A P) (frame A P (s.atPC (label c 0))) n
    C=frame A P (t.atPC (label c c.size)) ∧ (machine A P).table[code (read C)]=none := by
  dsimp only
  rw [execute,sound h _ _ _ _ (assembled c)]
  refine ⟨rfl,?_⟩
  rw [table]
  change (if stopped (stream c (label c c.size)) then _ else _)=_
  rw [exit_op]
  rfl

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.ordinary
