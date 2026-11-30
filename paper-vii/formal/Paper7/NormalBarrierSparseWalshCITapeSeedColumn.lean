import Paper7.NormalBarrierSparseWalshCITapeSeedDivision
import Paper7.NormalBarrierSparseWalshCITapeSeedNoncube

/-! The runtime parameters and one packed GUV seed suffice to
generate a complete degree-d binary word of a matrix column.
Long exponents stay in binary through shifts, Euclidean division,
MSB-first powering, and the final seed-field multiplication. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapeSeed
open QuadraticVerifier TraceSlices QuotientRecovery BinaryBasis BinaryModulus Condenser
open NativeDfsControl NativeDfsControl.Files NativeBinary
open MainUniform MainUniform.Numbers NativeJetBinaryPower

theorem binary_power {α:Type} (s:α→Word) (d:α→ℕ) (g v:(x:α)→Row (d x+1)) (bs:α→Word)
    (gg:Computes s (fun x=>RawTape.bits (g x))) (vv:Computes s (fun x=>RawTape.bits (v x))) (bb:Computes s bs) :
    Computes s (fun x=>RawTape.bits (value (g x) (v x) (bs x))) :=
  (gg.both (vv.both bb)).then_ (power_file.reindex (fun x:α=>(⟨d x,g x,v x,bs x⟩:Power_)))

theorem shift_low (k h i:ℕ) : uint (k+h) (i*2^k)=List.replicate k false++uint h i := by
  unfold uint
  rw [NativeBinaryGeometrySplit.low_split,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have zero:BitStream.low k (i*2^k) []=List.replicate k false := by
    rw [←NativeBinary.low_mod k (i*2^k),Nat.mul_mod_left,NativeBinary.low_zero]
  rw [zero]

structure Column_ where
  d:ℕ
  g:Row (d+1)
  a:Row (d+1)
  v:Row (d+1)
  w:ℕ
  m:ℕ
  n:ℕ
  pos:0<n
  b:ℕ
  i:Fin w
  j:Fin m
def Column_.shift (p:Column_):=p.b*p.j.val
def Column_.high (p:Column_):=p.n+p.w+1
def Column_.width (p:Column_):=p.shift+p.high
def Column_.e (p:Column_):=p.i.val*2^p.shift

theorem Column_.fit_i (p:Column_):p.i.val<2^p.high := p.i.isLt.trans (Nat.lt_two_pow_self.trans_le
  (Nat.pow_le_pow_right (by decide) (by dsimp only [Column_.high];omega)))
theorem Column_.fit_e (p:Column_):p.e<2^p.width := by
  rw [Column_.width,pow_add,Nat.mul_comm (2^p.shift)]
  exact Nat.mul_lt_mul_of_pos_right p.fit_i (Nat.two_pow_pos _)
theorem Column_.fit_n (p:Column_):p.n<2^p.width := Nat.lt_two_pow_self.trans_le
  (Nat.pow_le_pow_right (by decide) (by dsimp only [Column_.width,Column_.high];omega))

def Column_.division (p:Column_) : Divide:=⟨p.width,p.e,p.n,p.pos,p.fit_e,p.fit_n⟩
def Column_.out (p:Column_) := (columnWord p.g p.a p.v p.n p.b p.m p.i p.j).1
def Column_.remval (p:Column_) (r:Bool) := (resultD r p.division).reverse

theorem Column_.semantics (p:Column_) : (multiply p.g (value p.g p.a (p.remval false)) (value p.g p.v (p.remval true))).1=p.out := by
  apply (decoding p.g).injective
  rw [(multiply_exact ..).1,power_value,power_value,show decode p.g p.out=_ from (columnWord_exact ..).1]
  have quo:=NativeJetBinaryPower.padded_exact p.width (p.e/p.n) ((Nat.div_le_self ..).trans_lt p.fit_e)
  have rem_:=NativeJetBinaryPower.padded_exact p.width (p.e%p.n) ((Nat.mod_le ..).trans_lt p.fit_e)
  change _^exponent ((uint p.width (p.e/p.n)).reverse)*_^exponent ((uint p.width (p.e%p.n)).reverse)=_
  unfold uint;rw [quo,rem_];simp only [Column_.e,Column_.shift,←pow_mul]

theorem column_file {α:Type} (s:α→Word) (p:α→Column_)
    (gg:Computes s (fun x=>RawTape.bits (p x).g)) (aa:Computes s (fun x=>RawTape.bits (p x).a))
    (vv:Computes s (fun x=>RawTape.bits (p x).v)) (n_:N s (fun x=>(p x).n))
    (w_:N s (fun x=>(p x).w)) (b_:N s (fun x=>(p x).b))
    (i_:N s (fun x=>(p x).i.val)) (j_:N s (fun x=>(p x).j.val)) :
    Computes s (fun x=>RawTape.bits (p x).out) := by
  let v:=fun x=>p x
  have shift:N s (fun x=>(v x).shift):=mul b_ j_
  have high:N s (fun x=>(v x).high):=plus (plus n_ w_) (const s 1)
  have width:N s (fun x=>(v x).width):=plus shift high
  have prefix_:Computes s (fun x=>List.replicate (v x).shift false):=by
    let k:=fun x=>(v x).shift
    have bit_:=substitute (fun x=>tally (k x)) (fun _=>[false])
    apply (shift.then_ bit_.computes).congr;intro x
    rw [←List.map_eq_flatMap,List.map_const',tally,List.length_replicate]
  have e_:Computes s (fun x=>uint (v x).width (v x).e):=
    (prefix_.append (little_ s _ _ (fun x=>(v x).fit_i) high i_)).congr (fun x=>(shift_low (v x).shift (v x).high (v x).i.val).symm)
  have nn:=little_ s _ _ (fun x=>(v x).fit_n) width n_
  have exponentFile (r:Bool):Computes s (fun x=>(v x).remval r):=by
    let job:=fun x=>(v x).division
    exact (divided s job width e_ nn r).then_ (WordRows.reverse_file _).computes
  have ax:=binary_power s (fun x=>(p x).d) _ _ _ gg aa (exponentFile false)
  have bx:=binary_power s (fun x=>(p x).d) _ _ _ gg vv (exponentFile true)
  exact (physical_mult s (fun x=>(p x).d) _ _ _ gg ax bx).congr (fun x=>congrArg RawTape.bits (v x).semantics)

end Paper7.NormalBarrier.SparseWalshCI.TapeSeed
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.column_file

