import Paper7.NativePublicQueryMeasure

/-! The second pass expands real public bits into literal records and
runs the fixed header and body printers at actual source markers. -/
namespace Paper7.NativeBoolean.ParameterStream
open WordSimulation.MultiTape CounterCode Stmt Emitter
open RawFamily (Token)

def dispatch (H T:Printer Symbol (k+1)):Token (k+1)→Printer Symbol (k+1)
  | .parameter i=>if i=Fin.last k then H else empty
  | .payload b=>text (List.replicate 18 (.literal b))
  | .end_=>T

def scratch (H T:Printer Symbol (k+1)):=max H.scratch T.scratch

theorem dispatch_space (H T:Printer Symbol (k+1)) (s:Token (k+1)):
    (dispatch H T s).scratch≤scratch H T:=by
  cases s with
  | parameter i=>
    change (if i=Fin.last k then H else empty).scratch≤_
    split
    · exact Nat.le_max_left ..
    · exact Nat.zero_le _
  | end_=>exact Nat.le_max_right ..
  | payload b=>
    have zero (n:ℕ):(text (List.replicate n (Symbol.literal b)):Printer Symbol (k+1)).scratch=0:=by
      induction n with
      | zero=>rfl
      | succ n ih=>change max 0 (text (List.replicate n (Symbol.literal b))).scratch=0;rw [ih];rfl
    change (text _).scratch≤_
    rw [zero];exact Nat.zero_le _

def generate (H T:Printer Symbol (k+1)) (s:Token (k+1)):Stmt Symbol (k+1+scratch H T):=
  (dispatch H T s).stmt (source (k+1) (scratch H T))
    ((workspace (k+1) (scratch H T)).trim (dispatch_space H T s))
def price (H T:Printer Symbol (k+1)):Fee:=.add (.add H.fee T.fee) (.fixed 20)

theorem dispatch_price (H T:Printer Symbol (k+1)) (s:Token (k+1)) (N:ℕ):
    (dispatch H T s).fee.eval N+1≤(price H T).eval N:=by
  have repeated (n:ℕ) (b:Bool):(text (List.replicate n (Symbol.literal b)):Printer Symbol (k+1)).fee.eval N=n+1:=by
    induction n with
    | zero=>rfl
    | succ n ih=>change 1+(text (List.replicate n (Symbol.literal b))).fee.eval N=n+1+1;omega
  cases s with
  | parameter i=>
    change (if i=Fin.last k then H else empty).fee.eval N+1≤_
    split <;>simp only [empty,price,Fee.eval] <;>omega
  | end_=>simp only [dispatch,price,Fee.eval];omega
  | payload b=>simp only [dispatch,repeated,price,Fee.eval];omega

theorem generate_one (H T:Printer Symbol (k+1)) (v:Fin (k+1)→ℕ) (out:List Symbol)
    (N:ℕ) (bound:∀i,v i≤N) (s:Token (k+1)):
    Fold.Bounded (generate H T) ((price H T).eval N) (store (scratch H T) v out) [s]
      (store (scratch H T) v (out++(dispatch H T s).text v)):=by
  let P:=dispatch H T s;let d:=scratch H T
  let w:=(workspace (k+1) d).trim (dispatch_space H T s)
  have outside:Before (source (k+1) d) w:=fun i=>i.isLt
  have clear_:Clear (store d v out) w:=by
    intro i
    change (if h:k+1+i.val<k+1 then v ⟨k+1+i.val,h⟩ else 0)=0
    simp
  have limits:Limited (store d v out) (source (k+1) d) N:=by
    intro i
    change (rawValues d v∘source (k+1) d) i≤N
    rw [input_at];exact bound i
  obtain ⟨t,ht,ran⟩:=P.run (source (k+1) d) w (store d v out) N outside clear_ limits
  change Does (generate H T s) (store d v out) t
    (write (store d v out) (P.text (rawValues d v∘source (k+1) d))) at ran
  rw [input_at] at ran
  exact Fold.single_pass ran ((Nat.add_le_add_right ht 1).trans (dispatch_price H T s N))

theorem generate_all (H T:Printer Symbol (k+1)) (v:Fin (k+1)→ℕ) (out:List Symbol)
    (N:ℕ) (bound:∀i,v i≤N) (xs:List (Token (k+1))):
    Fold.Bounded (generate H T) ((price H T).eval N) (store (scratch H T) v out) xs
      (store (scratch H T) v (out++xs.flatMap (fun s=>(dispatch H T s).text v))):=by
  induction xs generalizing out with
  | nil=>simpa using Fold.empty_pass (generate H T) ((price H T).eval N) (store (scratch H T) v out)
  | cons s ss ih=>
    have h:=(generate_one H T v out N bound s).append (ih (out++(dispatch H T s).text v))
    simpa only [List.flatMap_cons,List.append_assoc] using h

def output (H T:Printer Symbol (k+1)) (v:Fin k→ℕ) (pre:List Bool):=
  H.text (dimensions v pre)++pre.flatMap (fun b=>List.replicate 18 (Symbol.literal b))++T.text (dimensions v pre)

theorem header_output (H T:Printer Symbol (k+1)) (v p:Fin (k+1)→ℕ) (n:ℕ) (hn:n≤k):
    (RawFamily.header p n (by omega)).flatMap (fun s=>(dispatch H T s).text v)=[]:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have ne:(⟨n,by omega⟩:Fin (k+1))≠Fin.last k:=by intro h;have hv:=congrArg Fin.val h;change n=k at hv;omega
    simp only [RawFamily.header,List.flatMap_append,ih (by omega),List.nil_append]
    have one:(dispatch H T (Token.parameter ⟨n,by omega⟩)).text v=[]:=by simp only [dispatch,if_neg ne,empty]
    simp [List.flatMap_replicate,one]

theorem source_output (H T:Printer Symbol (k+1)) (v:Fin k→ℕ) (pre:List Bool):
    (sourceFile v pre).flatMap (fun s=>(dispatch H T s).text (dimensions v pre))=output H T v pre:=by
  simp only [sourceFile,List.flatMap_append,header_output H T (dimensions v pre) (extend v 0) k le_rfl]
  simp only [List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatMap_map,
    dispatch,ite_true,text_value,output,List.append_assoc]

theorem original_generate (H T:Printer Symbol (k+1)) (v:Fin k→ℕ) (pre:List Bool)
    (N:ℕ) (bound:∀i,dimensions v pre i≤N):
    Fold.Bounded (generate H T) ((price H T).eval N)
      (store (scratch H T) (dimensions v pre) []) (sourceFile v pre)
      (store (scratch H T) (dimensions v pre) (output H T v pre)):=by
  have h:=generate_all H T (dimensions v pre) [] N bound (sourceFile v pre)
  simpa only [List.nil_append,source_output] using h

#print axioms original_generate
end Paper7.NativeBoolean.ParameterStream
