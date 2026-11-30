import Paper7.CircuitEncodingCounts
import Paper7.QuadraticVerifierSelectedTape
import Paper7.NormalBarrierMinimax

/-! The compact table runs once per dense assignment. Each input or
predecessor is fetched from a concrete Boolean list and the unary or
binary truth table is read at its actual index. The cube recursion
branches at one coordinate per level and holds one assignment stack. -/

namespace Paper7.CircuitEncoding.Enumeration
open SharedCircuit QuadraticVerifier.SelectedTape

def fetch (a : List.Vector Bool w) (r : List.Vector Bool n) : Wire (Fin w) n → Bool×ℕ
  | .inl i => readVector a i
  | .inr i => readVector r i

theorem fetch_exact (a : List.Vector Bool w) (r : List.Vector Bool n) (v : Wire (Fin w) n) :
    (fetch a r v).1=Sum.elim a.get r.get v ∧ (fetch a r v).2≤w+n := by
  cases v with
  | inl i => exact ⟨readVector_value ..,(readVector_cost ..).trans (Nat.le_add_right _ _)⟩
  | inr i => exact ⟨readVector_value ..,(readVector_cost ..).trans (Nat.le_add_left _ _)⟩

def step (a : List.Vector Bool w) (r : List.Vector Bool n) : Op (Fin w) n → Bool×ℕ
  | .constant b => (b,1)
  | .unary f v =>
    let z := fetch a r v
    let b := read [f false,f true] z.1.toNat
    (b.1,z.2+b.2)
  | .binary f v u =>
    let z := fetch a r v
    let y := fetch a r u
    let b := table f z.1 y.1
    (b.1,z.2+y.2+b.2)

theorem step_exact (a : List.Vector Bool w) (r : List.Vector Bool n) (g : Op (Fin w) n) :
    (step a r g).1=g.value a.get r.get ∧ (step a r g).2≤2*(w+n)+4 := by
  cases g with
  | constant b => exact ⟨rfl,by change 1≤_; omega⟩
  | unary f v =>
    obtain ⟨z,zc⟩ := fetch_exact a r v
    have unary (b : Bool) : (read [f false,f true] b.toNat).1=f b := by cases b <;> rfl
    have t := read_cost [f false,f true] (fetch a r v).1.toNat
    exact ⟨(unary _).trans (congrArg f z),by change _+_≤_; simp only [List.length_cons,List.length_nil] at t; omega⟩
  | binary f v u =>
    obtain ⟨z,zc⟩ := fetch_exact a r v
    obtain ⟨y,yc⟩ := fetch_exact a r u
    have val := table_value f (fetch a r v).1 (fetch a r u).1
    have cost := table_cost f (fetch a r v).1 (fetch a r u).1
    exact ⟨val.trans (by rw [z,y]; rfl),by change _+_+_≤_; omega⟩

def execute : {n : ℕ} → Program (Op (Fin w)) n → List.Vector Bool w → Report n
  | _,.empty,_ => ⟨List.Vector.nil,0⟩
  | _,.push p g,a =>
    let r := execute p a
    let v := step a r.bits g
    ⟨List.Vector.cons v.1 r.bits,r.visits+v.2+1⟩

theorem execute_exact (p : Program (Op (Fin w)) n) (a : List.Vector Bool w) :
    (execute p a).bits.get=p.run (Op.value a.get) ∧ (execute p a).visits≤n*(2*(w+n)+5) := by
  induction p with
  | empty => exact ⟨funext (fun i => i.elim0),by simp [execute]⟩
  | @push n p g ih =>
    obtain ⟨val,cost⟩ := step_exact a (execute p a).bits g
    constructor
    · funext i
      refine Fin.cases ?_ (fun j => congrFun ih.1 j) i
      change (step a (execute p a).bits g).1=_
      rw [val,ih.1]; rfl
    · change (execute p a).visits+(step a (execute p a).bits g).2+1≤_
      nlinarith only [cost,ih.2]

def sample (c : Circuit (Fin w)) (x : Fin w→Bool) : Bool×ℕ :=
  let a := List.Vector.ofFn x
  let r := execute c.table a
  let v := fetch a r.bits c.output
  (v.1,w+r.visits+v.2)

def price (w g : ℕ) := w+g*(2*(w+g)+5)+(w+g)

theorem sample_exact (c : Circuit (Fin w)) (x : Fin w→Bool) :
    (sample c x).1=c.eval x ∧ (sample c x).2≤price w c.gates := by
  let a := List.Vector.ofFn x
  obtain ⟨val,cost⟩ := execute_exact c.table a
  obtain ⟨z,read⟩ := fetch_exact a (execute c.table a).bits c.output
  have ax : a.get=x := by funext i; exact List.Vector.get_ofFn .. 
  refine ⟨z.trans ?_,by change w+(execute c.table a).visits+(fetch a (execute c.table a).bits c.output).2≤_; unfold price; omega⟩
  rw [val,ax]; rfl

structure Total where
  yes : ℕ
  work : ℕ
  calls : ℕ
  depth : ℕ

def cube : (n : ℕ) → ((Fin n→Bool)→Bool×ℕ) → Total
  | 0,f => let z := f Fin.elim0; ⟨z.1.toNat,z.2,1,1⟩
  | n+1,f =>
    let a := cube n (fun x => f (Fin.cons false x))
    let b := cube n (fun x => f (Fin.cons true x))
    ⟨a.yes+b.yes,a.work+b.work,a.calls+b.calls,1+max a.depth b.depth⟩

theorem cube_exact (n : ℕ) (f : (Fin n→Bool)→Bool×ℕ) (budget : ℕ) (cost : ∀x,(f x).2≤budget) :
    (cube n f).yes=∑x,(f x).1.toNat ∧ (cube n f).work≤2^n*budget ∧
    (cube n f).calls=2^n ∧ (cube n f).depth=n+1 := by
  induction n with
  | zero =>
    simp only [cube,pow_zero,one_mul]
    refine ⟨?_,cost _,by trivial,by trivial⟩
    rw [Fintype.sum_unique]
    exact congrArg (fun x => (f x).1.toNat) (funext (fun i => i.elim0))
  | succ n ih =>
    obtain ⟨az,aw,ac,ad⟩ := ih (fun x => f (Fin.cons false x)) (fun _ => cost _)
    obtain ⟨bz,bw,bc,bd⟩ := ih (fun x => f (Fin.cons true x)) (fun _ => cost _)
    rw [NormalBarrier.Minimax.word_sum,Fintype.sum_bool]
    simp only [cube,az,bz,ac,bc,ad,bd,max_self,pow_succ]
    exact ⟨Nat.add_comm ..,by nlinarith only [aw,bw],by omega,by omega⟩

def scan (c : Circuit (Fin w)) := cube (used c).length (sample (compact c))

theorem scan_exact (c : Circuit (Fin w)) :
    (scan c).yes=Nat.card (accepting (compact c)) ∧
    (scan c).yes*2^(w-(used c).length)=Nat.card (accepting c) ∧
    (scan c).work≤2^(used c).length*price (used c).length (compact c).gates ∧
    (scan c).calls=2^(used c).length ∧ (scan c).depth=(used c).length+1 := by
  classical
  obtain ⟨val,work,calls,depth⟩ := cube_exact (used c).length (sample (compact c)) _ (fun x => (sample_exact _ x).2)
  have nums : (scan c).yes=Nat.card (accepting (compact c)) := by
    rw [scan,val,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro x _
    rw [(sample_exact ..).1]
    cases h : (compact c).eval x <;> simp
  exact ⟨nums,by rw [nums,count_factor c],work,calls,depth⟩

end Paper7.CircuitEncoding.Enumeration
#print axioms Paper7.CircuitEncoding.Enumeration.scan_exact
