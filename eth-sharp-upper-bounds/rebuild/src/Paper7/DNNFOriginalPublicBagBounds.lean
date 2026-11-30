import Paper7.DNNFOriginalPublicBagProgram

/-! The boolean evaluator never seeks outside a fixed work arena. Row
count includes both packed outputs and their copy back into the bank. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.Interpreter Cell
open Cell.Hardware

def ceiling (t a : ℕ):=maxAddress t a+2*(a+1)

theorem packed_limit (t : ℕ) (p : PairPort a) : Packed.address t p<ceiling t a:=by
  rcases p with (_|j)|(_|j) <;> simp [Packed.address,Packed.index,ceiling] <;> omega

theorem scatter_inside (ps : List Flat.Scatter.Move) (B : ℕ) (fit : ∀p∈ps,p.1<B ∧ p.2<B) :
    Flat.Inside B (Flat.Scatter.program ps) := by
  intro r hr
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hr
  exact ⟨(fit p hp).1,(fit p hp).1,(fit p hp).2⟩

theorem step_inside (s c t a : ℕ) (separate : s+a+1≤c) (room : c+a+1≤t) : Flat.Inside (ceiling t a) (stepRows s c t a):=by
  let B:=ceiling t a
  have grow : maxAddress t a≤B:=Nat.le_add_right _ _
  have room' : t≤B:=by dsimp [B,ceiling];rw [work_address];omega
  intro r hr
  rcases List.mem_append.mp hr with left|right
  · rcases List.mem_append.mp left with cell|scatter
    · exact Flat.extend_inside grow (row_range (c+1) (s+1) c s t a (by omega) (by omega) (by omega) (by omega)) r cell
    · apply scatter_inside _ B _ r scatter
      intro p hp
      obtain ⟨v,rfl⟩:=Packed.origins t a p hp
      exact ⟨(Packed.src_below t v).trans_le grow,packed_limit t v⟩
  · apply scatter_inside _ B _ r right
    intro p hp
    obtain ⟨v,rfl⟩:=source s c t a p hp
    refine ⟨packed_limit t v,?_⟩
    rcases v with z|z <;> have h:=fit z <;> change _+offset z<B <;> omega

theorem sweep_inside (carry t a w slot : ℕ) (sep : location slot a w≤carry) (room : carry+a+1≤t) :
    Flat.Inside (ceiling t a) (sweep carry t a w slot):=by
  induction w generalizing slot with
  | zero=>simp [sweep,Flat.Inside]
  | succ w ih=>
    have tail : location (slot+(a+1)) a w≤carry:=by rw [next_slot];exact sep
    have sep' : slot+(a+1)≤carry:=(Nat.le_add_right _ _).trans tail
    intro r hr
    rcases List.mem_append.mp hr with first|rest
    · exact step_inside slot carry t a (by omega) room r first
    · exact ih (slot+(a+1)) tail r rest

theorem seed_inside (x s c t a : ℕ) (raw_ : x+a≤s) (sep : s≤c) (room : c+a+1≤t) :
    Flat.Inside (ceiling t a) (seed x c a):=by
  have grow : t≤ceiling t a:=by unfold ceiling;rw [work_address];omega
  apply scatter_inside
  intro r hr
  obtain ⟨p,rfl⟩:=seed_located x c a r hr
  have dest:=fit p
  constructor
  · cases p with
    | present=>change 0<ceiling t a;omega
    | bit j=>change x+j.val<ceiling t a;have :=j.isLt;omega
  · change c+offset p<ceiling t a;omega

theorem inside (x slot carry t a w q : ℕ) (bounds : location x a q≤slot) (sep : location slot a w≤carry) (room : carry+a+1≤t) :
    Flat.Inside (ceiling t a) (sortRows slot carry t a w q x):=by
  induction q generalizing x with
  | zero=>simp [sortRows,Flat.Inside]
  | succ q ih=>
    have tail : location (x+(a+1)) a q≤slot:=by rw [next_slot];exact bounds
    have field : x+(a+1)≤slot:=(Nat.le_add_right _ _).trans tail
    have low : slot≤carry:=(Nat.le_add_right _ _).trans sep
    intro r hr
    rcases List.mem_append.mp hr with prev|add
    · exact ih _ tail r prev
    · rcases List.mem_append.mp add with first|rest
      · exact seed_inside x slot carry t a (by omega) low room r first
      · exact sweep_inside carry t a w slot sep room r rest

theorem pair_count (x y u v s n : ℕ) : (Packed.Writer.series x y u v s n).length=2*n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [Packed.Writer.series,List.range_succ,Packed.Writer.pair,List.flatMap_append] at ih ⊢;omega

theorem moves_count (t a : ℕ) : (Packed.moves t a).length=2+2*a:=by
  unfold Packed.moves
  have count (n : ℕ) : ((List.range n).flatMap (Packed.digitMoves t a)).length=2*n:=by
    induction n with
    | zero=>rfl
    | succ n ih=>simp [List.range_succ,Packed.digitMoves,List.flatMap_append] at ih ⊢;omega
  simp [Packed.flagMoves,count];omega

theorem step_count (s c t a : ℕ) : (stepRows s c t a).length=21*a+15:=by
  simp only [stepRows,Packed.body_,Flat.Scatter.program,List.length_append,List.length_map,total_rows,moves_count,copies,pair_count]
  omega

theorem sweep_count (c t a w s : ℕ) : (sweep c t a w s).length=w*(21*a+15):=by
  induction w generalizing s with
  | zero=>simp [sweep]
  | succ w ih=>simp [sweep,step_count,ih,Nat.succ_mul,Nat.add_comm]

theorem count (x s c t a w q : ℕ) : (sortRows s c t a w q x).length=q*(1+2*a+w*(21*a+15)):=by
  induction q generalizing x with
  | zero=>simp [sortRows]
  | succ q ih=>
    simp only [sortRows,List.length_append,ih,insertion,sweep_count,seed,Flat.Scatter.program,List.length_map,seedMoves,List.length_cons,pair_count,Nat.succ_mul]
    omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.inside
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.count
