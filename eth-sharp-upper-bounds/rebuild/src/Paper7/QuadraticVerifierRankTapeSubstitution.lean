import Paper7.QuadraticVerifierRankTapeStage

/-! Restrict a physically encoded quadratic row to a solved affine
equation. Each old coefficient is obtained by a sequential read of a
Boolean tape; all output Boolean operations and emissions are counted. -/

namespace Paper7.QuadraticVerifier.RankReduction.Tape

abbrev Reading := Bool × ℕ

structure Computes (v : Reading) (value : F) (cap : ℕ) : Prop where
  result : v.1=bit value
  cost : v.2≤cap

def xorRead (a b : Reading) : Reading := (Bool.xor a.1 b.1,a.2+b.2+1)
def andRead (a b : Reading) : Reading := (a.1 && b.1,a.2+b.2+1)

theorem bit_mul (a b : F) : bit (a*b)=(bit a && bit b) := by
  rcases field_zero_or_one a with ha | ha <;> rcases field_zero_or_one b with hb | hb <;> subst a <;> subst b <;> decide

theorem Computes.add (u : Computes a x k) (v : Computes b y t) :
    Computes (xorRead a b) (x+y) (k+t+1) :=
  ⟨by simp [xorRead,bit_add,u.result,v.result],by dsimp [xorRead]; exact Nat.add_le_add_right (Nat.add_le_add u.cost v.cost) 1⟩

theorem Computes.mul (u : Computes a x k) (v : Computes b y t) :
    Computes (andRead a b) (x*y) (k+t+1) :=
  ⟨by simp [andRead,bit_mul,u.result,v.result],by dsimp [andRead]; exact Nat.add_le_add_right (Nat.add_le_add u.cost v.cost) 1⟩

theorem Computes.weaken (h : Computes v x k) (le : k≤b) : Computes v x b := ⟨h.result,h.cost.trans le⟩

def readC (qs : List Bool) := readAt qs 0
def readL (qs : List Bool) (i : Fin n) := readAt qs (1+i.val)
def readQ (qs : List Bool) (i j : Fin n) := readAt qs (quadAddr i j)

theorem readC_exact (q : Poly n) : Computes (readC (encode q)) q.c (polyCells n) := by
  have h : 0<polyCells n := by unfold polyCells; omega
  rw [readC,readAt_exact _ _ (by rw [encode_length]; exact h)]
  exact ⟨by simp [encode,atCell],h⟩

theorem readL_exact (q : Poly n) (i : Fin n) : Computes (readL (encode q) i) (q.l i) (polyCells n) := by
  have h : 1+i.val<polyCells n := by unfold polyCells; omega
  rw [readL,readAt_exact _ _ (by rw [encode_length]; exact h)]
  exact ⟨by simp [encode,atCell,i.isLt],h⟩

theorem readQ_exact (q : Poly n) (i j : Fin n) : Computes (readQ (encode q) i j) (q.q i j) (polyCells n) := by
  rw [readQ,read_quad]
  exact ⟨rfl,quadAddr_lt i j⟩

def linearBit (q : List Bool) (i : Fin n) := xorRead (readL q i) (readQ q i i)
def slopeBit (q : List Bool) (i j : Fin n) := xorRead (readQ q i j) (readQ q j i)

theorem linearBit_exact (q : Poly n) (i : Fin n) :
    Computes (linearBit (encode q) i) ((affinePart q).l i) (polyCells n+polyCells n+1) := by
  simpa only [linearBit,affinePart,affine_l] using (readL_exact q i).add (readQ_exact q i i)

theorem slopeBit_exact (q : Poly n) (i j : Fin n) :
    Computes (slopeBit (encode q) i j) (q.q i j+q.q j i) (polyCells n+polyCells n+1) :=
  (readQ_exact q i j).add (readQ_exact q j i)

def substituteC (a q : List Bool) (p : Fin (n+1)) :=
  xorRead (readC q) (andRead (readC a) (linearBit q p))

def substituteL (a q : List Bool) (p : Fin (n+1)) (i : Fin n) :=
  let j := p.succAbove i
  xorRead (xorRead (readL q j) (andRead (readC a) (slopeBit q p j)))
    (andRead (linearBit q p) (linearBit a j))

def substituteQ (a q : List Bool) (p : Fin (n+1)) (i j : Fin n) :=
  let u := p.succAbove i
  let v := p.succAbove j
  xorRead (readQ q u v) (andRead (linearBit a u) (slopeBit q p v))

def outputBudget (n : ℕ) := 8*(polyCells (n+1)+1)

theorem substituteC_exact (a q : Poly (n+1)) (p : Fin (n+1)) :
    Computes (substituteC (encode a) (encode q) p) (replace (affinePart a) p q).c (outputBudget n) := by
  have h := (readC_exact q).add ((readC_exact a).mul (linearBit_exact q p))
  have cost := h.weaken (b:=outputBudget n) (by unfold outputBudget; omega)
  simpa only [substituteC,replace,Poly.addProduct,Poly.slope,Poly.erase,Affine.erase,
    poly_c,affine_c,affine_l,affinePart] using cost

theorem substituteL_exact (a q : Poly (n+1)) (p : Fin (n+1)) (i : Fin n) :
    Computes (substituteL (encode a) (encode q) p i) ((replace (affinePart a) p q).l i) (outputBudget n) := by
  let j := p.succAbove i
  have h := ((readL_exact q j).add ((readC_exact a).mul (slopeBit_exact q p j))).add
    ((linearBit_exact q p).mul (linearBit_exact a j))
  have cost := h.weaken (b:=outputBudget n) (by unfold outputBudget; omega)
  simpa only [substituteL,replace,Poly.addProduct,Poly.slope,Poly.erase,Affine.erase,
    poly_l,affine_c,affine_l,Function.comp_apply,affinePart,j] using cost

theorem substituteQ_exact (a q : Poly (n+1)) (p : Fin (n+1)) (i j : Fin n) :
    Computes (substituteQ (encode a) (encode q) p i j) ((replace (affinePart a) p q).q i j) (outputBudget n) := by
  let u := p.succAbove i
  let v := p.succAbove j
  have h := (readQ_exact q u v).add ((linearBit_exact a u).mul (slopeBit_exact q p v))
  have cost := h.weaken (b:=outputBudget n) (by unfold outputBudget; omega)
  simpa only [substituteQ,replace,Poly.addProduct,Poly.slope,Poly.erase,Affine.erase,
    poly_q,affine_l,Function.comp_apply,affinePart,u,v] using cost

def substituteCell (a q : List Bool) (p : Fin (n+1)) (k : ℕ) : Reading :=
  if k=0 then substituteC a q p
  else if lin : k-1<n then substituteL a q p ⟨k-1,lin⟩
  else if ok : k-1-n<n*n then
    let b := k-1-n
    have pos : 0<n := by
      by_contra! bad
      have hn : n=0 := by omega
      rw [hn,Nat.zero_mul] at ok
      exact Nat.not_lt_zero _ ok
    substituteQ a q p ⟨b/n,(Nat.div_lt_iff_lt_mul pos).mpr ok⟩ ⟨b%n,Nat.mod_lt _ pos⟩
  else (false,0)

theorem substituteCell_exact (a q : Poly (n+1)) (p : Fin (n+1)) (k : ℕ) :
    (substituteCell (encode a) (encode q) p k).1=atCell (replace (affinePart a) p q) k ∧
    (substituteCell (encode a) (encode q) p k).2≤outputBudget n := by
  unfold substituteCell atCell
  split_ifs
  · exact ⟨(substituteC_exact a q p).result,(substituteC_exact a q p).cost⟩
  · exact ⟨(substituteL_exact a q p _).result,(substituteL_exact a q p _).cost⟩
  · exact ⟨(substituteQ_exact a q p _ _).result,(substituteQ_exact a q p _ _).cost⟩
  · exact ⟨rfl,Nat.zero_le _⟩

def emit : List Reading → List Bool × ℕ
  | [] => ([],0)
  | u::rest => let R := emit rest; (u.1::R.1,u.2+1+R.2)

theorem emit_exact (xs : List Reading) (cap : ℕ) (bounded : ∀u∈xs,u.2≤cap) :
    (emit xs).1=xs.map Prod.fst ∧ (emit xs).2≤xs.length*(cap+1) := by
  induction xs with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons u us ih =>
    obtain ⟨eq,price⟩ := ih (fun v h => bounded v (List.mem_cons_of_mem _ h))
    have here := bounded u List.mem_cons_self
    exact ⟨congrArg (List.cons _) eq,by simp only [emit,List.length_cons,Nat.add_mul,one_mul]; omega⟩

def substituteTape (a q : List Bool) (p : Fin (n+1)) : List Bool × ℕ :=
  emit (List.ofFn (fun k : Fin (polyCells n) => substituteCell a q p k.val))

theorem substituteTape_exact (a q : Poly (n+1)) (p : Fin (n+1)) :
    (substituteTape (encode a) (encode q) p).1=encode (replace (affinePart a) p q) ∧
    (substituteTape (encode a) (encode q) p).2≤polyCells n*(outputBudget n+1) := by
  let f (k : Fin (polyCells n)) := substituteCell (encode a) (encode q) p k.val
  obtain ⟨eq,price⟩ := emit_exact (List.ofFn f) (outputBudget n) (by
    intro v mem; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp mem; exact (substituteCell_exact a q p k.val).2)
  refine ⟨eq.trans ?_,by simpa only [List.length_ofFn] using price⟩
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext k
  exact (substituteCell_exact a q p k.val).1

end Paper7.QuadraticVerifier.RankReduction.Tape

#print axioms Paper7.QuadraticVerifier.RankReduction.Tape.substituteTape_exact
