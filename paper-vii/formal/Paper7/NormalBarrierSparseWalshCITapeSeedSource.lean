import Paper7.NormalBarrierSparseWalshCITapeSeedModulus
import Paper7.NormalBarrierSparseWalshCITapeSampleBank
import Paper7.NativeDfsUnaryRecordList
import Paper7.MainUniformSchedule
import Paper7.MainUniformPublicPower

/-! From one actual topological circuit together with its binary
sparsity cap, print the padded width, truncated entropy, number of
seed bits, output blocks, seed count and the chosen monic modulus.
The cap's *length* suffices for choosing the maximum output entropy. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapeSeed
open QuadraticVerifier QuotientRecovery TraceSlices Condenser Parameters BinaryModulus
open NativeDfsControl NativeDfsControl.Files CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open MainUniform MainUniform.Numbers

structure Origin where
  n:ℕ
  c:Circuit (Fin n)
  s:ℕ
def Origin.source (p:Origin) := Files.pair (ExplicitFile.word p.c) (Code.field (Fields.width p.s) p.s)
def Origin.v (p:Origin):=(prepare p.n).width
def Origin.k (p:Origin):=min p.s (2^p.v)
def Origin.d (p:Origin) (t:ℕ):=Parameters.d t 128 p.v
def Origin.b (p:Origin) (t:ℕ):=Parameters.b t 128 p.v
def Origin.m (p:Origin) (t:ℕ):=Parameters.m t 128 p.v p.k
def Origin.q (p:Origin) (t:ℕ):=Parameters.q t 128 p.v

theorem width_ : N Origin.source Origin.n :=
 (fst_ (fun p:Origin=>ExplicitFile.word p.c) _).computes.then_ (unaryHead Origin.n (fun p=>Code.write p.c)).computes

theorem padded_ : N Origin.source Origin.v := by
  let r:=rem_ width_ (const Origin.source 2) (fun _=>by decide)
  apply (plus width_ r).congr;intro p
  apply congrArg tally
  unfold Origin.v prepare
  by_cases h:Even p.n
  · rw [if_pos h];change p.n+p.n%2=p.n;rw [Nat.even_iff.mp h,Nat.add_zero]
  · rw [if_neg h];have ne:p.n%2≠0:=fun z=>h (Nat.even_iff.mpr z);change p.n+p.n%2=p.n+1;omega

theorem supplied : N Origin.source (fun p=>p.s.log2) := by
  let c:=fun p:Origin=>ExplicitFile.word p.c
  let f:=fun p:Origin=>Code.field (Fields.width p.s) p.s
  have w:N Origin.source (fun p=>Fields.width p.s):=(snd_ c f).length_.computes.congr (fun p=>congrArg tally (Code.field_length ..))
  exact (minus w (const Origin.source 1)).congr (fun p=>congrArg tally (show p.s.log2+1-1=p.s.log2 by omega))

theorem entropy_ : N Origin.source (fun p=>κ p.k) := by
  let g:=fun p:Origin=>p.s.log2
  let v:=Origin.v
  have choose:=chooseN (lt_ supplied padded_) supplied padded_
  apply (plus choose (const Origin.source 3)).congr;intro p
  apply congrArg (fun x=>tally (x+3))
  change (if decide (p.s.log2<p.v) then p.s.log2 else p.v)=(min p.s (2^p.v)).log2
  rw [show (min p.s (2^p.v)).log2=min p.s.log2 p.v by
    rw [Nat.log2_eq_log_two,Nat.log_monotone.map_min,Nat.log_pow (by decide),←Nat.log2_eq_log_two]]
  simp only [decide_eq_true_eq];split <;> omega

theorem positive_width (n:ℕ) (hp:0<n) : Nat.clog 2 (n+1)=Fields.width n := by
  rw [Fields.width,Nat.log2_eq_log_two]
  apply le_antisymm
  · exact (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_pow_succ_log_self (by decide) _)
  · exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr (Nat.lt_succ_of_le (Nat.pow_log_le_self 2 hp.ne'))

theorem budget_ : N Origin.source (fun p=>budget 128 p.v) :=
  plus (mul (const Origin.source (3*128)) (timesPower 2 (plus padded_ (const Origin.source 4)))) (const Origin.source 1)

theorem a_ : N Origin.source (fun p=>a 128 p.v) :=
 (Schedule.log_ _ _ (fun _=>Nat.succ_pos _) (plus budget_ (const Origin.source 1))).congr
   (fun _=>congrArg tally (positive_width _ (Nat.succ_pos _)))

theorem d_ (t:ℕ) : N Origin.source (fun p=>p.d t) :=mul (const _ (2*(t+1))) a_
theorem b_ (t:ℕ) : N Origin.source (fun p=>p.b t) :=mul (const _ (2*t)) a_
theorem m_ (t:ℕ) (pos:0<t) : N Origin.source (fun p=>p.m t) :=
  plus (quot entropy_ (b_ t) (fun _=>bp pos _ _)) (const _ 1)
theorem q_ (t:ℕ) : N Origin.source (fun p=>p.q t) :=
  PublicPower.from_ Origin.source (fun _=>2) (fun p=>p.d t) _ (fun _=>Nat.zero_lt_succ 1)
    (fun p=>(even_degree t 128 p.v).2) (fun p=>seed_bound t 128 p.v)
    (const _ 2) (d_ t) (timesPower (2*(t+1)) (mul (const _ 2) budget_))

def fieldArgs (k:ℕ) := Files.pair (tally (2^k)) (tally k)
theorem from_degree : Computes (fun k:{n:ℕ//0<n}=>fieldArgs k.val) (fun k=>RawTape.bits (modulus k.val)) := by
  let s:=fun k:{n:ℕ//0<n}=>fieldArgs k.val
  let ask:=fun k:{n:ℕ//0<n}=>tally k.val
  have hdr:Prints s ask:=snd_ (fun k:{n:ℕ//0<n}=>tally (2^k.val)) ask
  obtain ⟨D,o,A,e,one⟩:=physical
  obtain ⟨Z,z,B,b,go⟩:=Files.forward hdr D o
  have poly:PolyBound (fun n=>B*(n+1)^b+1+n*n*(A*(n+1)^e)+A*(n+1)^e):=by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨K,l,cap⟩:=poly
  refine ⟨Z,z,K,l,?_⟩;intro k
  let n:=(s k).length
  have len:n=2*2^k.val+k.val+1:=by simp only [n,s,fieldArgs,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
  have lim:2^k.val≤n:=by omega
  have fee:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega : k.val+1≤n+1) e)
  have ph:2^(k.val+k.val/2)≤n*n:=by
    rw [pow_add];exact Nat.mul_le_mul lim ((Nat.pow_le_pow_right (by decide) (Nat.div_le_self k.val 2)).trans lim)
  obtain ⟨u,ct,done_⟩:=one k.val k.property
  obtain ⟨t,cp,out_⟩:=go k _ u _ done_
  have clk:=ct.trans (Nat.mul_le_mul ph fee)
  have all_:=cap n
  dsimp only at all_
  exact ⟨t,by change t≤K*(n+1)^l;change t≤B*(n+1)^b+1+u at cp;omega,space_mono out_ (by
    change max (B*(n+1)^b) (A*(k.val+1)^e)≤K*(n+1)^l;omega)⟩

theorem original_field (t:ℕ) : Computes Origin.source (fun p=>RawTape.bits (modulus (p.d t))) :=
  ((q_ t).both (d_ t)).then_ (from_degree.reindex (fun p:Origin=>(⟨p.d t,(even_degree t 128 p.v).2⟩:{n:ℕ//0<n})))

end Paper7.NormalBarrier.SparseWalshCI.TapeSeed
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.original_field
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.m_

