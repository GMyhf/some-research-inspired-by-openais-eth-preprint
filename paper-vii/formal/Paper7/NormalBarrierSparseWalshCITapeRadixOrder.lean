import Paper7.NormalBarrierSparseWalshCITapeRadixData
import Mathlib.Data.List.Rotate

/-! Stable LSD radix sorting for arbitrary binary payloads, fixed-width
little-endian keys, duplicate keys, and empty files. Keys are restored
to their original orientation in the final file. -/
namespace Paper7.NormalBarrier.SparseWalshCI.TapeRadix
def digit (j : ℕ) (r : Record_) := r.1[j]?.getD false
def rank : ℕ→Record_→ℕ
  | 0,_=>0
  | n+1,r=>rank n r + if digit n r then 2^n else 0

theorem bounded (j : ℕ) (r : Record_) : rank j r<2^j := by
  induction j with
  | zero=>simp [rank]
  | succ j ih=>rw [rank,pow_succ];cases digit j r <;> simp <;> omega

theorem read_rank (n : ℕ) (a b : Record_) (same : rank n a=rank n b) :
    ∀j<n,digit j a=digit j b := by
  induction n with
  | zero=>simp
  | succ n ih=>
    have ha:=bounded n a
    have hb:=bounded n b
    have h : digit n a=digit n b ∧ rank n a=rank n b := by
      cases x:digit n a <;> cases y:digit n b <;> simp [rank,x,y] at same ⊢ <;> omega
    intro j hj
    by_cases e:j=n
    · simpa [e] using h.1
    · exact ih h.2 j (by omega)

theorem rank_identifies {K : ℕ} (a b : Record_) (aw : a.1.length=K) (bw : b.1.length=K) :
    rank K a=rank K b ↔ a.1=b.1 := by
  constructor
  · intro h
    apply List.ext_getElem (aw.trans bw.symm)
    intro i ai bi
    simpa [digit,List.getElem?_eq_getElem ai,List.getElem?_eq_getElem bi] using read_rank K a b h i (aw ▸ ai)
  · intro h
    have equalRank : ∀ n,rank n a=rank n b := by
      intro n;induction n with
      | zero=>rfl
      | succ m ih=>simp [rank,digit,h,ih]
    exact equalRank _

def group (p : Record_→Bool) (b : Bool) (xs : List Record_) := xs.filter (fun a=>p a==b)
def arrange (p : Record_→Bool) (xs : List Record_) := group p false xs++group p true xs
def order (xs : List Record_) : ℕ→List Record_
  | 0=>xs
  | n+1=>arrange (digit n) (order xs n)

theorem arranged_perm (p : Record_→Bool) (xs : List Record_) : (arrange p xs).Perm xs := by
  simpa [arrange,group] using List.filter_append_perm (fun r=> !(p r)) xs

theorem order_perm (xs : List Record_) (n : ℕ) : (order xs n).Perm xs := by
  induction n with
  | zero=>exact .refl _
  | succ n ih=>exact (arranged_perm _ _).trans ih

theorem ordered (xs : List Record_) (n : ℕ) : (order xs n).Pairwise (fun a b=>rank n a≤rank n b) := by
  induction n with
  | zero=>exact List.pairwise_of_forall (fun _ _=>le_rfl)
  | succ n ih=>
    have part (side : Bool) : (group (digit n) side (order xs n)).Pairwise (fun a b=>rank (n+1) a≤rank (n+1) b) := by
      apply (ih.filter (fun r=>digit n r==side)).imp_of_mem
      intro a b am bm le
      have ha:digit n a=side:=beq_iff_eq.mp (List.mem_filter.mp am).2
      have hb:digit n b=side:=beq_iff_eq.mp (List.mem_filter.mp bm).2
      simp [rank,ha,hb,le]
    apply List.pairwise_append.mpr
    refine ⟨part false,part true,?_⟩
    intro a am b bm
    have ha:digit n a=false:=beq_iff_eq.mp (List.mem_filter.mp am).2
    have hb:digit n b=true:=beq_iff_eq.mp (List.mem_filter.mp bm).2
    have low:=bounded n a
    simp [rank,ha,hb];omega

theorem same_key_order (xs : List Record_) (key : List Bool) (n : ℕ) :
    (order xs n).filter (fun r=>r.1==key)=xs.filter (fun r=>r.1==key) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have condition (side : Bool) (r : Record_) :
        ((r.1==key) && (digit n r==side))=(if digit n (key,[]) = side then r.1==key else false) := by
      by_cases e:r.1=key
      · have d : digit n r=digit n (key,[]) := by simp [digit,e]
        cases a:digit n (key,[]) <;> cases side <;> simp [e,d,a]
      · have d : (r.1==key)=false:=beq_eq_false_iff_ne.mpr e
        simp [d]
    simp only [order,arrange,group,List.filter_append,List.filter_filter,condition]
    cases h:digit n (key,[]) <;> simpa [h] using ih

def turn (j : ℕ) (r : Record_) : Record_ := (r.1.rotate j,r.2)
theorem rotate_turn (j : ℕ) (r : Record_) : rotate (turn j r)=turn (j+1) r := by
  have one (u : Record_) : rotate u=turn 1 u := by
    rcases u with ⟨l,p⟩; cases l with
    | nil=>rfl
    | cons x l=>simp [rotate,turn]
  simp [one,turn,List.rotate_rotate]
theorem first_turn (j : ℕ) (r : Record_) (room : j<r.1.length) : first (turn j r)=digit j r := by
  simp [first,turn,digit,List.head?_rotate room]

theorem select_turn (j : ℕ) (ys : List Record_) (room : ∀r∈ys,j<r.1.length) (b : Bool) :
    selected b (ys.map (turn j))=(group (digit j) b ys).map (turn (j+1)) := by
  have filters : ys.filter ((fun r=>first r==b) ∘ turn j)=group (digit j) b ys := by
    apply List.filter_congr;intro r hr
    simp [first_turn j r (room r hr)]
  simp only [selected,List.filter_map,filters,List.map_map]
  apply List.map_congr_left
  intro r _
  exact rotate_turn j r

def passes (xs : List Record_) : ℕ→List Record_
  | 0=>xs
  | j+1=>pass (passes xs j)

theorem intermediate (K : ℕ) (xs : List Record_) (uniform : ∀r∈xs,r.1.length=K) (n : ℕ) (room : n≤K) :
    passes xs n=(order xs n).map (turn n) := by
  induction n with
  | zero=>
    have start : turn 0=id:=by funext r;simp [turn]
    simp [passes,order,start]
  | succ n ih=>
    have fits (r : Record_) (mem : r∈order xs n) : n<r.1.length := by
      rw [uniform r ((order_perm xs n).mem_iff.mp mem)];omega
    simp only [passes,ih (by omega),pass,select_turn n _ fits,order,arrange,List.map_append]

theorem sorted (K : ℕ) (xs : List Record_) (uniform : ∀r∈xs,r.1.length=K) :
    passes xs K=order xs K := by
  rw [intermediate K xs uniform K le_rfl]
  trans (order xs K).map id
  · apply List.map_congr_left;intro r h
    have w:=uniform r ((order_perm xs K).mem_iff.mp h)
    simp [turn,←w]
  · simp

theorem pass_uniform (xs : List Record_) (K : ℕ) (u : ∀r∈xs,r.1.length=K) : ∀r∈pass xs,r.1.length=K := by
  have group_ (b : Bool) (r : Record_) (h : r∈selected b xs) : r.1.length=K := by
    obtain ⟨a,am,rfl⟩:=List.mem_map.mp h
    have len:=u a (List.mem_filter.mp am).1
    rcases a with ⟨l,p⟩;cases l <;> simpa [rotate] using len
  intro r h
  exact (List.mem_append.mp h).elim (group_ false r) (group_ true r)

end Paper7.NormalBarrier.SparseWalshCI.TapeRadix
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeRadix.sorted
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeRadix.ordered
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeRadix.same_key_order

