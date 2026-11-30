import Paper7.NormalBarrierQuotientPivotRows
import Paper7.NativeDfsPolynomialChoice

/-! A polynomial-time fold of a physical list of self-delimiting
records. The empty suffix is detected from its word length and each
worker is called on the real head and the current, short accumulator. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.FoldFiles
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def frames : List Word → Word
  | []=>[]
  | x::xs=>Files.pair x (frames xs)
theorem length_ (xs : List Word) : xs.length≤(frames xs).length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.length_cons,frames,NativeDfsLeaf.Product.pair_size];omega
theorem drop_le (xs : List Word) (j : ℕ) : (frames (xs.drop j)).length≤(frames xs).length := by
  induction xs generalizing j with
  | nil=>simp
  | cons x xs ih=>
    cases j with
    | zero=>rfl
    | succ j=>simp only [List.drop_succ_cons,frames,NativeDfsLeaf.Product.pair_size];have:=ih j;omega

variable {α : Type}
def base (ls : α→List Word) (acc : α→ℕ→Word) (x : α) := Files.pair (frames (ls x)) (acc x 0)
def n (ls : α→List Word) (x : α) := (ls x).length+1
def st (ls : α→List Word) (acc : α→ℕ→Word) (x : α) (i : ℕ) :=
  Files.pair (frames ((ls x).drop i)) (acc x (min i (ls x).length))
abbrev Job (ls : α→List Word) := Σx,Fin (n ls x)
abbrev Live (ls : α→List Word) := Σx,Fin (ls x).length
def ask (ls : α→List Word) (acc : α→ℕ→Word) (x : Live ls) := Files.pair (ls x.1)[x.2.val] (acc x.1 x.2.val)
def got (ls : α→List Word) (acc : α→ℕ→Word) (x : Live ls) := acc x.1 (x.2.val+1)
def active (ls : α→List Word) (p : Live ls) : Job ls := ⟨p.1,⟨p.2.val,Nat.lt_succ_of_lt p.2.isLt⟩⟩
def last_ (ls : α→List Word) (x : α) : Job ls := ⟨x,⟨(ls x).length,Nat.lt_succ_self _⟩⟩

theorem step (ls : α→List Word) (acc : α→ℕ→Word) (perform : Computes (ask ls acc) (got ls acc)) :
    Computes (TraceClock.from_ (n ls) (st ls acc)) (TraceClock.into (n ls) (st ls acc)) := by
  let src := TraceClock.from_ (n ls) (st ls acc)
  let out := TraceClock.into (n ls) (st ls acc)
  let remain := fun p : Job ls=>frames ((ls p.1).drop p.2.val)
  let old := fun p : Job ls=>acc p.1 (min p.2.val (ls p.1).length)
  let done_ := fun p : Job ls=>decide ((remain p).length=0)
  have skip := dropOne (fun _ : Job ls=>false) (fun p=>st ls acc p.1 p.2.val)
  have tail_ : Prints src remain := skip.then_ (fst_ remain old)
  have keep : Prints src old := skip.then_ (snd_ remain old)
  have test : Prints src (fun p=>[done_ p]) :=
    (tail_.ifEmpty (constant src [true]) (constant src [false])).congr (by intro p;by_cases h:(remain p).length=0 <;>simp only [done_,h,decide_true,decide_false,if_true,if_false])
  let head := fun p : Live ls=>(ls p.1)[p.2.val]
  let rest := fun p : Live ls=>frames ((ls p.1).drop (p.2.val+1))
  have decomp (p : Live ls) : remain (active ls p) = Files.pair (head p) (rest p) := by
    change frames ((ls p.1).drop p.2.val)=_
    rw [←List.getElem_cons_drop p.2.isLt];rfl
  have saved : Prints (src∘active ls) (fun p=>Files.pair (head p) (rest p)) :=
    (tail_.reindex (active ls)).congr decomp
  have left : Computes (src∘active ls) (out∘active ls) := by
    have prior : Prints (src∘active ls) (fun p=>acc p.1 p.2.val) := (keep.reindex (active ls)).congr
      (by intro p;change acc p.1 (min p.2.val (ls p.1).length)=_;rw [Nat.min_eq_left p.2.isLt.le])
    have task : Computes (src∘active ls) (ask ls acc) := (saved.first.both prior).computes
    have resp := task.then_ perform
    have next := saved.second.computes.both resp
    apply ((constant (src∘active ls) [false]).computes.append next).congr
    intro p;have lt := p.2.isLt
    change false::Files.pair (rest p) (acc p.1 (p.2.val+1))=decide (p.2.val+1=(ls p.1).length+1)::_ 
    rw [decide_eq_false (by omega)];congr 2
    change acc p.1 (p.2.val+1)=acc p.1 (min (p.2.val+1) (ls p.1).length)
    rw [Nat.min_eq_left (by omega)]
  have right : Computes (src∘last_ ls) (out∘last_ ls) := by
    apply ((skip.reindex (last_ ls)).tag true).computes.congr;intro x
    simp [out,TraceClock.into,n,last_,st,List.drop_eq_nil_iff.mpr (show (ls x).length≤(ls x).length+1 by omega)]
  refine Computes.partition src out done_ test (active ls) (last_ ls) left right ?_
  rintro ⟨x,j⟩
  by_cases hj : j.val<(ls x).length
  · let p : Live ls := ⟨x,⟨j.val,hj⟩⟩
    refine Or.inl ⟨p,rfl,?_⟩
    change decide ((remain (active ls p)).length=0)=false
    rw [decomp,NativeDfsLeaf.Product.pair_size];simp
  · have jv : j.val=(ls x).length := by have:=j.isLt;change j.val<(ls x).length+1 at this;omega
    refine Or.inr ⟨x,?_,?_⟩
    · congr 1;apply Fin.ext;exact jv
    · simp [done_,remain,jv,frames]

theorem polynomial (ls : α→List Word) (acc : α→ℕ→Word) (perform : Computes (ask ls acc) (got ls acc))
    (H h : ℕ) (small : ∀ x j, j≤(ls x).length → (acc x j).length≤H*((base ls acc x).length+1)^h) :
    Computes (base ls acc) (fun x=>acc x (ls x).length) := by
  let s:=base ls acc
  let st_:=st ls acc
  let z:=fun x=>acc x (ls x).length
  have init : Prints s (fun x=>st_ x 0) := (copy s).congr (by intro x;simp [s,base,st_,st])
  have fin_eq : (fun x=>st_ x (n ls x))=(fun x=>Files.pair [] (z x)) := by
    funext x;simp [st_,st,n,z,frames,List.drop_eq_nil_iff.mpr (show (ls x).length≤(ls x).length+1 by omega)]
  have finish : Prints (fun x=>st_ x (n ls x)) z := fin_eq ▸ snd_ (fun _:α=>[]) z
  obtain ⟨D,o,A,e,go⟩ := step ls acc perform
  have one : TraceClock.Runs (TraceClock.from_ (n ls) st_) (TraceClock.into (n ls) st_) (fun _=>1) :=
    ⟨D,o,A,e,fun p=>by simpa only [Nat.one_mul] using go p⟩
  have poly : PolyBound (fun n=>n+H*(n+1)^h) := by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨B,b,bill⟩ := poly
  have sizes (x : α) (j : ℕ) (_ : j≤n ls x) : (st_ x j).length≤B*((s x).length+1)^b := by
    apply le_trans _ (bill (s x).length)
    have cur:=small x (min j (ls x).length) (Nat.min_le_right ..)
    have tail_:=drop_le (ls x) j
    change (Files.pair (frames ((ls x).drop j)) _).length≤(s x).length+H*((s x).length+1)^h
    rw [NativeDfsLeaf.Product.pair_size]
    have src : (s x).length=2*(frames (ls x)).length+(acc x 0).length+1 := NativeDfsLeaf.Product.pair_size ..
    change (acc x (min j (ls x).length)).length≤H*((s x).length+1)^h at cur
    omega
  obtain ⟨M,m,C,c,fold⟩ := TraceClock.repeated s z (n ls) (fun _=>1) st_ (fun _=>Nat.zero_lt_succ _)
    (fun _=>Nat.zero_lt_one) B b sizes init finish one
  refine ⟨M,m,C,c+1,?_⟩;intro x
  obtain ⟨t,ct,ok⟩ := fold x
  have lim : n ls x≤(s x).length+1 := by
    have h:=length_ (ls x);change (ls x).length+1≤(Files.pair (frames (ls x)) _).length+1
    rw [NativeDfsLeaf.Product.pair_size];omega
  have cap : n ls x*1*(C*((s x).length+1)^c)≤C*((s x).length+1)^(c+1) := calc
    _ ≤ ((s x).length+1)*(C*((s x).length+1)^c) := Nat.mul_le_mul_right _ (by simpa using lim)
    _ = _ := by rw [pow_succ];ring
  refine ⟨t,ct.trans cap,space_mono ok ?_⟩
  exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.zero_lt_succ _) (by decide))).trans cap

end Paper7.NormalBarrier.QuotientRecovery.FoldFiles
#print axioms Paper7.NormalBarrier.QuotientRecovery.FoldFiles.polynomial

