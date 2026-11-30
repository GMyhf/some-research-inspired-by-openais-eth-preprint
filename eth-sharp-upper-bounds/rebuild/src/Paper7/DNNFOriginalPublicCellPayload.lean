import Paper7.DNNFOriginalPublicCellFlags

/-! The variable-width payload loop consists of a single fixed kernel
per digit, placed consecutively. Every result bit of every earlier
iteration remains in the final physical Boolean memory. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.Interpreter

def stride:=payload.gates+2
def arena (b i : ℕ):=b+i*stride
def digitKeys (x y best extra i : ℕ) : Fin 4→ℕ := ![best,extra,x+i,y+i]
def payloadRows (x y best extra b : ℕ) : ℕ→List Row
  | 0=>[]
  | i+1=>payloadRows x y best extra b i++Flat.Relative.instantiated payload (digitKeys x y best extra i) (arena b i)
def payloadAt (b i : ℕ) (p : Fin 2) := arena b i+payload.gates+p.val

theorem payload_high (x y best extra b n : ℕ) : Flat.Above b (payloadRows x y best extra b n) := by
  induction n with
  | zero=>simp [payloadRows,Flat.Above]
  | succ i ih=>
    intro r h
    rcases List.mem_append.mp h with prev|latest
    · exact ih r prev
    · exact (Nat.le_add_right b (i*stride)).trans (Flat.Relative.occupied payload _ _ r latest)

theorem payload_before (b i j : ℕ) (h : j < i) (p : Fin 2) : payloadAt b j p < arena b i := by
  have le_:=Nat.mul_le_mul_right stride (show j+1 ≤ i from by omega)
  rw [Nat.succ_mul] at le_
  have p':=p.isLt
  change b+j*stride+payload.gates+p.val<b+i*stride
  change j*stride+(payload.gates+2) ≤ i*stride at le_
  omega

theorem payload_value (m : ℤ→Bool) (x y best extra b n : ℕ) (hx : x+n≤b) (hy : y+n≤b) (hb : best<b) (he : extra<b) :
    let M:=rows 0 m (payloadRows x y best extra b n)
    ∀i,i<n→∀p : Fin 2,M (payloadAt b i p)=payload.run (fun j=>m (digitKeys x y best extra i j)) p := by
  induction n with
  | zero=>simp
  | succ n ih=>
    let prior:=payloadRows x y best extra b n
    let M:=rows 0 m prior
    let key:=digitKeys x y best extra n
    let addr:=arena b n
    have low (j : Fin 4) : key j<b:=by fin_cases j <;> simp [key,digitKeys] <;> omega
    have ba : b≤addr:=Nat.le_add_right _ _
    have un (j : Fin 4) : M (key j)=m (key j):=Flat.unchanged m b prior (payload_high x y best extra b n) _ (low _)
    have last:=Flat.Relative.output payload key addr (fun j=>(low j).trans_le ba) M
    rw [funext un] at last
    dsimp only
    rw [payloadRows,Flat.rows_append]
    intro i hi p
    by_cases atEnd : i=n
    · subst i;exact last p
    · have lt : i<n:=by omega
      have was:=ih (by omega) (by omega) i lt p
      have stays:=Flat.unchanged M addr (Flat.Relative.instantiated payload key addr) (Flat.Relative.occupied payload key addr)
        (payloadAt b i p) (payload_before b n i lt p)
      exact stays.trans was

def body (x y c d t a : ℕ) :=
  header x y c d t a++payloadRows x y (flagAt t 0) (flagAt t 1) (startDigits t) a

def result (t : ℕ) : PairPort a→ℕ
  | .inl .present=>flagAt t 2 | .inr .present=>flagAt t 1
  | .inl (.bit j)=>payloadAt (startDigits t) j.val 0
  | .inr (.bit j)=>payloadAt (startDigits t) j.val 1

theorem all_ports (m : ℤ→Bool) (x y c d t a : ℕ) (hx : x+a≤t) (hy : y+a≤t) (hc : c<t) (hd : d<t) :
    (fun z : PairPort a=>rows 0 m (body x y c d t a) (result t z))=(splitBlock a).run (inputs m x y c d) := by
  let v:=inputs (a := a) m x y c d
  let f:=flags.run (flagInput v ((rawLess a false).run v ()) ((rawLess a true).run v ()))
  let M:=rows 0 m (header x y c d t a)
  let b:=startDigits t
  have hb (j : Fin 3) : flagAt t j<b:=by dsimp [b,flagAt,startDigits];omega
  have tb : t≤b:=by dsimp [b,startDigits,flagBase];omega
  obtain ⟨fl,stay⟩:=header_value m x y c d t a hx hy hc hd
  have vals:=payload_value M x y (flagAt t 0) (flagAt t 1) b a (hx.trans tb) (hy.trans tb) (hb _) (hb _)
  have keep (j : Fin 3) : rows 0 M (payloadRows x y (flagAt t 0) (flagAt t 1) b a) (flagAt t j)=f j:=
    (Flat.unchanged M b _ (payload_high x y (flagAt t 0) (flagAt t 1) b a) _ (hb j)).trans (fl j)
  have inputs_ (u : Fin a) : (fun i=>M (digitKeys x y (flagAt t 0) (flagAt t 1) u.val i))=digits v (f 0) (f 1) u:=by
    funext i;fin_cases i
    · exact fl 0
    · exact fl 1
    · exact stay (x+u.val) (by have:=u.isLt;omega)
    · exact stay (y+u.val) (by have:=u.isLt;omega)
  rw [←split]
  funext z
  rw [body,Flat.rows_append]
  rcases z with (_|j)|(_|j)
  · exact keep 2
  · exact (vals _ j.isLt 0).trans (congrArg (fun v=>payload.run v 0) (inputs_ j))
  · exact keep 1
  · exact (vals _ j.isLt 1).trans (congrArg (fun v=>payload.run v 1) (inputs_ j))

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.all_ports
