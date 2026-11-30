import Paper7.WilliamsIKWDesignTape
import Paper7.WilliamsIKWReconstructLanguage
import Paper7.WilliamsIKWFixedClock

noncomputable section
namespace Paper7.WilliamsIKW.Generator
open MainUniform MainUniform.Numbers MainUniform.SumDispatch
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open CircuitEncoding ReductionLanguages WilliamsCertificate WilliamsHierarchy
structure Setting where
  u:Word
  s:ℕ
  Q:ℕ
  prime_s:s.Prime
  prime_Q:Q.Prime
namespace Setting
def advice (h:Setting):Word:=Files.pair (Code.field (bits h.s) h.s) (Files.pair (Code.field (bits h.Q) h.Q) h.u)
def length_ (h:Setting):ℕ:=2*h.advice.length+1+h.u.length
def width (p:WilliamsHierarchy.Program) (A:ℕ) (h:Setting):ℕ:=witnessWidth p A h.u.length
def seeds (p:WilliamsHierarchy.Program) (A:ℕ) (h:Setting):ℕ:=h.Q^(width p A h*h.s)
def cap (h:Setting):ℕ:=Universal.space 5 h.length_
theorem width_pos (p:WilliamsHierarchy.Program) (A:ℕ) (h:Setting):0<width p A h:=by
  change 0<A*(h.u.length+1)+1+(A*(h.u.length+1)+2+WilliamsTableau.lanes p);omega
end Setting
structure Budget (p:WilliamsHierarchy.Program) (A k:ℕ) (S:Shape) (h:Setting):Prop where
  size:Setting.width p A h≤h.s
  rounds:S.rounds.at_ h.u.length≤h.s^k
  prime_s:2^bits h.s≤h.cap
  prime_Q:2^bits h.Q≤h.cap
  seed_room:Setting.seeds p A h≤h.cap
  witness_room:2^(Setting.width p A h)+S.proofSize.at_ (h.u.length+h.Q)≤h.cap
structure Question (p:WilliamsHierarchy.Program) (A k:ℕ) (S:Shape) where
  setting:Setting
  budget:Budget p A k S setting
  x:Fin setting.u.length→Bool
namespace Question
def raw (r:Question p A k S):Word:=Files.pair r.setting.advice (List.ofFn r.x)
def target (r:Question p A k S):Input:=⟨r.setting.u.length,r.x⟩
theorem size (r:Question p A k S):r.raw.length=r.setting.length_:=by
  simp only [raw,Setting.length_,NativeDfsLeaf.Product.pair_size,List.length_ofFn];omega
end Question
structure Guess (p:WilliamsHierarchy.Program) (A k:ℕ) (S:Shape) where
  r:Question p A k S
  w:Fin r.setting.cap→Bool
namespace Guess
variable {p:WilliamsHierarchy.Program} {A k:ℕ} {S:Shape}
abbrev G:=Guess p A k S
def h (g:G (p:=p) (A:=A) (k:=k) (S:=S)):=g.r.setting
def n (g:Guess p A k S):ℕ:=g.h.u.length
def m (g:Guess p A k S):ℕ:=Setting.width p A g.h
def R (g:Guess p A k S):ℕ:=S.rounds.at_ g.n
def P (g:Guess p A k S):ℕ:=S.proofSize.at_ (g.n+g.h.Q)
def file (g:Guess p A k S):Word:=disk g.r.raw (List.ofFn g.w)
def table (g:Guess p A k S) (i:Fin (2^g.m)):Bool:=g.w (i.castLE ((Nat.le_add_right ..).trans g.r.budget.witness_room))
def proof_ (g:Guess p A k S) (i:Fin g.P):Bool:=
  g.w ⟨2^g.m+i.val,(Nat.add_lt_add_left i.isLt _).trans_le g.r.budget.witness_room⟩
theorem parts:Computes (file (p:=p) (A:=A) (k:=k) (S:=S)) (fun g=>g.r.raw) ∧
    Computes (file (p:=p) (A:=A) (k:=k) (S:=S)) (fun g=>List.ofFn g.w):=by
  let f:=fun g:Guess p A k S=>(⟨g.r.raw,List.ofFn g.w⟩:Batch)
  exact ⟨Batch.parsed.1.reindex f,Batch.parsed.2.reindex f⟩
variable (p A k S)
abbrev F:=file (p:=p) (A:=A) (k:=k) (S:=S)
theorem src:Computes (F p A k S) (fun g=>g.h.u):=parts.1.first.second.second
theorem input:Computes (F p A k S) (fun g=>List.ofFn g.r.x):=parts.1.second
theorem len:N (F p A k S) n:=(NativeValueOracle.Capped.totalize (src p A k S)).length_.computes
theorem cap_:N (F p A k S) (fun g=>g.h.cap):=
  ((NativeValueOracle.Capped.totalize parts.2).length_.computes).congr (fun g=>by simp only [List.length_ofFn,h])
theorem read_nat {α:Type} {s:α→Word} (v cap:α→ℕ) (legal:∀x,2^bits (v x)≤cap x)
    (raw:Computes s (fun x=>Code.field (bits (v x)) (v x))) (bound:N s cap):N s v:=by
  have width:N s (bits∘v):=((NativeValueOracle.Capped.totalize raw).length_.computes).congr
    (fun x=>congrArg tally (Code.field_length ..))
  have pow_:=TupleWords.Grid.power s (fun _=>2) (bits∘v) cap (fun _=>Nat.zero_lt_two) legal (const s 2) width bound
  apply (WilliamsLex.numeric (bits∘v) (fun x=>FiniteThreshold.digits (bits (v x)) (v x)) width pow_ raw).congr
  intro x;exact congrArg tally (FiniteThreshold.number_digits _ _ Nat.lt_log2_self)
theorem s_:N (F p A k S) (fun g=>g.h.s):=read_nat _ _ (fun g=>g.r.budget.prime_s) parts.1.first.first (cap_ p A k S)
theorem q_:N (F p A k S) (fun g=>g.h.Q):=read_nat _ _ (fun g=>g.r.budget.prime_Q) parts.1.first.second.first (cap_ p A k S)
theorem width_:N (F p A k S) m:=by
  let f:=F p A k S
  have clk:=mul (const f A) (plus (len p A k S) (const f 1))
  exact plus (plus clk (const f 1)) (plus (plus clk (const f 2)) (const f (WilliamsTableau.lanes p)))
theorem poly {α:Type} {s:α→Word} {v:α→ℕ} (c:Polynomial) (x:N s v):N s (fun a=>c.at_ (v a)):=
  mul (const s c.coefficient) (timesPower c.degree (plus x (const s 1)))
theorem rounds_:N (F p A k S) R:=poly S.rounds (len p A k S)
theorem proof_size:N (F p A k S) P:=poly S.proofSize (plus (len p A k S) (q_ p A k S))
theorem table_len:N (F p A k S) (fun g=>2^g.m):=
  TupleWords.Grid.power _ (fun _=>2) _ _ (fun _=>Nat.zero_lt_two)
    (fun g=>(Nat.le_add_right ..).trans g.r.budget.witness_room) (const _ 2) (width_ p A k S) (cap_ p A k S)
theorem seed_size:N (F p A k S) (fun g=>Setting.seeds p A g.h):=
  TupleWords.Grid.power _ _ _ _ (fun g=>g.h.prime_Q.pos) (fun g=>g.r.budget.seed_room) (q_ p A k S)
    (mul (width_ p A k S) (s_ p A k S)) (cap_ p A k S)
end Guess
end Paper7.WilliamsIKW.Generator
#print axioms Paper7.WilliamsIKW.Generator.Guess.seed_size
