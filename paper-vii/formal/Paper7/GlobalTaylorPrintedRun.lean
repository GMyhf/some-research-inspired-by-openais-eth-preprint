import Paper7.GlobalTaylorBytecode

/-! The binary source printer uses sign-magnitude reduced rational
constants and stack arithmetic. Its old-row and current-row addresses
are read by the same ordinary register semantics as the Taylor circuit. -/
namespace Paper7.GlobalTaylor.Printed
open TreeDescent SharedCircuit CircuitRows ScalarBits
open scoped Classical
variable {I:Type}

def lookup {m:ℕ} (v:Fin m→ℚ) (i:ℕ):ℚ:=if h:i<m then v ⟨i,h⟩ else 0

def act {m n d:ℕ} (v:Addr (Fin m) n d→ℚ) (s:List ℚ):Token→List ℚ
  | .input i=>lookup (fun a=>v (.inl (.inl a))) i::s
  | .old i k=>lookup (fun a=>lookup (fun j=>v (.inl (.inr (a,j)))) k) i::s
  | .earlier k=>lookup (fun j=>v (.inr j)) k::s
  | .lit q=>q::s
  | .add=>match s with|b::a::tail=>(a+b)::tail|_=>[]
  | .mul=>match s with|b::a::tail=>(a*b)::tail|_=>[]

theorem atom_value {m n d:ℕ} (v:Addr (Fin m) n d→ℚ) (w:TreeDescent.Wire ℚ (Addr (Fin m) n d)) (s:List ℚ):
    act v s (atom w)=w.eval v::s:=by
  rcases w with ((i|⟨a,k⟩)|j)|q <;>simp [atom,act,lookup,TreeDescent.Wire.eval]

theorem stack {m n d:ℕ} (v:Addr (Fin m) n d→ℚ) (e:Expr ℚ (Addr (Fin m) n d)) (after:List Token) (s:List ℚ):
    (post e after).foldl (act v) s=after.foldl (act v) (e.value v::s):=by
  induction e generalizing s after with
  | atom w=>exact congrArg (List.foldl (act v) · after) (atom_value v w s)
  | binary op a b ihA ihB=>cases op <;>simp only [post,ihA,ihB,List.foldl_cons,act,Expr.value,Op.eval]

def small (P:ℕ) (q:ℚ):Prop:=q.num.natAbs≤P ∧ q.den≤P
def safe {A:Type} (P:ℕ):Expr ℚ A→Prop
  | .atom (.inr q)=>small P q | .atom (.inl _)=>True
  | .binary _ a b=>safe P a ∧ safe P b
theorem small0 (P:ℕ) (hp:1≤P):small P 0:=by simpa [small] using hp
theorem small1 (P:ℕ) (hp:1≤P):small P (-1):=by simpa [small] using hp
theorem smallneg (P:ℕ) (q:ℚ) (hq:small P q):small P (-q):=by simpa [small,Rat.neg_num] using hq

theorem safe_sum {A:Type} (P:ℕ) (hp:1≤P) (k:ℕ) (f:Fin k→Expr ℚ A) (all_:∀i,safe P (f i)):safe P (sumExpr k f):=by
  induction k with
  | zero=>exact small0 P hp
  | succ k ih=>exact ⟨all_ 0,ih (fun j=>f j.succ) (fun j=>all_ j.succ)⟩

theorem safe_arg {n d:ℕ} (v:Fin n→ℚ) (P:ℕ) (hp:1≤P) (a:GlobalTaylor.Wire I n) (k:Fin (d+1))
    (width:small P (a.value 0 v)):safe P (arg a k):=by
  cases a with
  | ref i=>trivial
  | constant c=>by_cases h:k.val=0 <;>simp only [arg,CircuitRows.read,lifted,Sum.map_inr,id_eq,safe]
                · rw [if_pos h];exact width
                · rw [if_neg h];exact small0 P hp
  | input i=>by_cases h:k.val=1
             · simp only [arg,CircuitRows.read,if_pos h,lifted,Sum.map_inl,safe]
             · simpa only [arg,CircuitRows.read,if_neg h,lifted,Sum.map_inr,id_eq,safe] using small0 P hp

theorem safe_row {n:ℕ} (d:ℕ) (v:Fin n→ℚ) (g:Gate I n) (k:Fin (d+1)) (P:ℕ) (hp:1≤P)
    (bound:∀q∈observed v g,small P q):safe P (row d v g k):=by
  cases g with
  | add a b=>exact ⟨safe_arg v P hp a k (bound _ (by simp [observed])),safe_arg v P hp b k (bound _ (by simp [observed]))⟩
  | sub a b=>exact ⟨safe_arg v P hp a k (bound _ (by simp [observed])),small1 P hp,safe_arg v P hp b k (bound _ (by simp [observed]))⟩
  | mul a b=>apply safe_sum P hp;intro i;exact ⟨safe_arg v P hp a _ (bound _ (by simp [observed])),safe_arg v P hp b _ (bound _ (by simp [observed]))⟩
  | inv a=>
    have b:=bound (a.value 0 v)⁻¹ (by simp [observed])
    by_cases h:k.val=0
    · simpa only [row,if_pos h,safe] using b
    · simp only [row,if_neg h,safe];refine ⟨smallneg _ _ b,safe_sum P hp _ _ ?_⟩
      intro j;exact ⟨safe_arg v P hp a _ (bound _ (by simp [observed])),True.intro⟩

theorem post_fits {m n d:ℕ} (W P:ℕ) (width:P<2^W) (vm:m≤2^W) (prev:n≤2^W) (deg:d+1≤2^W) (e:Expr ℚ (Addr (Fin m) n d))
    (he:safe P e) (tail:List Token) (ht:∀t∈tail,Fits W t):∀t∈post e tail,Fits W t:=by
  have pos:0<2^W:=Nat.two_pow_pos _
  induction e generalizing tail with
  | atom w=>
    intro t mem;rcases List.mem_cons.mp mem with eq_|old
    · subst t
      rcases w with ((i|⟨a,k⟩)|j)|q
      · exact ⟨i.isLt.trans_le vm,pos⟩
      · exact ⟨a.isLt.trans_le prev,k.isLt.trans_le deg⟩
      · exact ⟨j.isLt.trans_le deg,pos⟩
      · exact ⟨he.1.trans_lt width,he.2.trans_lt width⟩
    · exact ht t old
  | binary o a b ihA ihB=>
    cases o <;>apply ihA he.1 _ <;>apply ihB he.2 _ <;>intro t mem <;>rcases List.mem_cons.mp mem with rfl|h
    all_goals first | exact ⟨pos,pos⟩ | exact ht _ h

theorem bytes_value {m n d:ℕ} (W P:ℕ) (width:P<2^W) (vm:m≤2^W) (prev:n≤2^W) (deg:d+1≤2^W)
    (e:Expr ℚ (Addr (Fin m) n d)) (he:safe P e) (v:Addr (Fin m) n d→ℚ):
    let code:=post e [];let bits:=file W code
    (fetch W bits code.length).foldl (act v) []=[e.value v] ∧ bits.length=(2*e.ops+1)*(3+2*W):=by
  have fit:=post_fits W P width vm prev deg e he [] (by simp)
  refine ⟨?_,?_⟩
  · rw [fetch_file W _ fit];exact stack v e [] []
  · rw [file_length,post_count];simp

end Paper7.GlobalTaylor.Printed
#print axioms Paper7.GlobalTaylor.Printed.bytes_value
#print axioms Paper7.GlobalTaylor.Printed.safe_row
