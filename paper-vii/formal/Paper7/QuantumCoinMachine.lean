import Paper7.QuantumReachableTable

/-! An ordinary fair-coin machine on its fixed bounded read-only input.
The output is append-only and its contents do not enter the transition.
Each work tape is initially blank, has an integer head, and can write
only its currently scanned cell before moving by at most one. -/
namespace Paper7.QuantumCoinMachine
open QuantumFiniteAbsorption
inductive Move where | left | still | right deriving DecidableEq
def shift (m:Move) (i:ℤ):ℤ:=match m with | .left=>i-1 | .still=>i | .right=>i+1
def home (m:Move) (i:Fin (L+2)):Fin (L+2):=⟨min ((shift m i.val).toNat) (L+1),by omega⟩
structure Output (n:ℕ) where
  cursor:Fin (n+1)
  bits:Fin n→Bool
def append (s:Output n) (o:Option Bool):Output n:=
  match o with
  | none=>s
  | some b=>if h:s.cursor.val<n then ⟨⟨s.cursor.val+1,by omega⟩,Function.update s.bits ⟨s.cursor.val,h⟩ b⟩ else s
structure Config (Q:Type) (k L n:ℕ) where
  control:Q
  inputHead:Fin (L+2)
  head:Fin k→ℤ
  tape:Fin k→ℤ→Bool
  out:Output n
structure Op (Q:Type) (k:ℕ) where
  control:Q
  inputMove:Move
  motion:Fin k→Move
  write:Fin k→Option Bool
  send:Option Bool
structure Machine (Q:Type) (k:ℕ) where
  initial:Q
  decide:Q→Fin 4→(Fin k→Bool)→Bool→Option (Op Q k)
def start (m:Machine Q k) (L n:ℕ):Config Q k L n:=⟨m.initial,0,fun _=>0,fun _ _=>false,⟨0,fun _=>false⟩⟩
def next (a:Op Q k) (q:Config Q k L n):Config Q k L n:=⟨a.control,home a.inputMove q.inputHead,
  fun i=>shift (a.motion i) (q.head i),fun i=>match a.write i with
  | none=>q.tape i | some b=>Function.update (q.tape i) (q.head i) b,append q.out a.send⟩
def table (m:Machine Q k) (x:Fin (L+2)→Fin 4) (out:Output n→Bool):Table (Config Q k L n):=fun q b=>
  match m.decide q.control (x q.inputHead) (fun i=>q.tape i (q.head i)) b with
  | none=>.inl (out q.out)
  | some a=>.inr (next a q)
theorem local_write (a:Op Q k) (q:Config Q k L n) (i:Fin k) (z:ℤ) (ne:z≠q.head i):
    (next a q).tape i z=q.tape i z:=by unfold next;dsimp only;cases h:a.write i <;>simp [Function.update_of_ne ne]
theorem speed (a:Op Q k) (q:Config Q k L n) (i:Fin k):q.head i-1≤(next a q).head i ∧ (next a q).head i≤q.head i+1:=by
  change _≤shift (a.motion i) (q.head i) ∧ shift (a.motion i) (q.head i)≤_
  cases a.motion i <;>simp [shift] <;>omega
#print axioms local_write
end Paper7.QuantumCoinMachine
