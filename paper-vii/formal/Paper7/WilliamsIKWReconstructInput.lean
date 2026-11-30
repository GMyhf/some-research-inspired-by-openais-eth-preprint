import Paper7.WilliamsIKWExtract
import Paper7.WilliamsIKWValueTape
import Paper7.WilliamsIKWUniversal

/-! Raw reconstruction queries carry one Boolean address after an advice
header. Exponential witness space pays for both the whole proposed table
and the full field grid; the header itself contains only a polynomial-size
circuit, distinguishing examples, and the grid's logarithmic width. -/
noncomputable section
namespace Paper7.WilliamsIKW.Reconstruction
open MainUniform MainUniform.Numbers MainUniform.SumDispatch
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open CircuitEncoding ReductionLanguages WilliamsCertificate
structure Header where
  m:ℕ
  nonempty:0<m
  Q:ℕ
  prime:Q.Prime
  N:ℕ
  C:Circuit (Fin (Fiber.Width m Q))
  h:ℕ
  anchor:Fin h→Fin m→Bool
  label:Fin h→Bool
namespace Header
def row (r:Header) (j:Fin r.h):Word:=Files.pair (List.ofFn (r.anchor j)) [r.label j]
def rows (r:Header):Word:=Records.serial (List.ofFn r.row)
def padding (r:Header):ℕ:=r.m*bits r.Q
def body (r:Header):Word:=Files.pair (tally r.m) (Files.pair (tally r.Q) (Files.pair (tally r.N)
  (Files.pair (tally r.h) (Files.pair (ExplicitFile.word r.C) (Files.pair r.rows (tally r.padding))))))
theorem pad_lower (r:Header):r.padding≤r.body.length:=by
  simp only [body,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate];omega
theorem width_lower (r:Header):r.m≤r.body.length:=by
  simp only [body,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate];omega
end Header
structure Question where
  h:Header
  x:Fin h.m→Bool
def Question.file (r:Question):Word:=Files.pair r.h.body (List.ofFn r.x)
def Question.capacity (r:Question):ℕ:=2^(r.file.length+1)
theorem capacities (r:Question):2^r.h.m≤r.capacity ∧ r.h.Q^r.h.m≤r.capacity:=by
  have h:r.h.body.length≤r.file.length+1:=by simp only [Question.file,NativeDfsLeaf.Product.pair_size];omega
  refine ⟨Nat.pow_le_pow_right Nat.zero_lt_two (r.h.width_lower.trans h),?_⟩
  have power:r.h.Q≤2^bits r.h.Q:=(Nat.lt_log2_self (n:=r.h.Q)).le
  calc r.h.Q^r.h.m≤(2^bits r.h.Q)^r.h.m:=Nat.pow_le_pow_left power _
       _=2^r.h.padding:=by rw [←pow_mul];unfold Header.padding;rw [Nat.mul_comm]
       _≤r.capacity:=Nat.pow_le_pow_right Nat.zero_lt_two (r.h.pad_lower.trans h)
structure Guess where
  r:Question
  w:Fin r.capacity→Bool
namespace Guess
def file (a:Guess):Word:=disk a.r.file (List.ofFn a.w)
def tab (a:Guess) (j:Fin (2^a.r.h.m)):Bool:=a.w (j.castLE (capacities a.r).1)
def function (a:Guess):Extension.Table a.r.h.m:=fun x=>a.tab ((Residues.cubeEnum _).symm x)
theorem parts:Computes file (fun a=>a.r.file) ∧ Computes file (fun a=>List.ofFn a.w):=by
  let u:=fun a:Guess=>(⟨a.r.file,List.ofFn a.w⟩:Batch)
  exact ⟨Batch.parsed.1.reindex u,Batch.parsed.2.reindex u⟩
def R (a:Guess):Header:=a.r.h
theorem header:Computes file (Header.body∘R):=parts.1.first
theorem query:Computes file (fun a=>List.ofFn a.r.x):=parts.1.second
theorem m_:N file (fun a=>(R a).m):=header.first
theorem q_:N file (fun a=>(R a).Q):=header.second.first
theorem n_:N file (fun a=>(R a).N):=header.second.second.first
theorem h_:N file (fun a=>(R a).h):=header.second.second.second.first
theorem circuit:Computes file (fun a=>ExplicitFile.word (R a).C):=header.second.second.second.second.first
theorem anchors:Computes file (fun a=>(R a).rows):=header.second.second.second.second.second.first
theorem cap:N file (fun a=>a.r.capacity):=
  ((NativeValueOracle.Capped.totalize parts.2).length_.computes).congr (fun x=>by simp only [List.length_ofFn])
theorem width_:N file (fun a=>2^(R a).m):=TupleWords.Grid.power file (fun _=>2) _ _
    (fun _=>Nat.zero_lt_two) (fun a=>(capacities a.r).1) (const file 2) m_ cap
theorem grid_:N file (fun a=>(R a).Q^(R a).m):=TupleWords.Grid.power file _ _ _
    (fun a=>(R a).prime.pos) (fun a=>(capacities a.r).2) q_ m_ cap
theorem table:Computes file (fun a=>List.ofFn a.tab):=by
  let n:=fun a:Guess=>2^(R a).m;let t:=key file (n:=n)
  have old:=source file n
  have bits_:Computes t (fun a=>[a.1.tab a.2]):=
    FilterRank.bit_ t (fun z=>z.1.r.capacity) (fun z i=>z.1.w i) (fun z=>z.2.castLE (capacities z.1.r).1)
      (old.then_ (parts.2.reindex Sigma.fst)) (ordinal file n)
  exact ClausePrefix.Raw.bitsFrom n tab width_ bits_
end Guess
end Paper7.WilliamsIKW.Reconstruction
#print axioms Paper7.WilliamsIKW.Reconstruction.Guess.table
#print axioms Paper7.WilliamsIKW.Reconstruction.Guess.grid_
