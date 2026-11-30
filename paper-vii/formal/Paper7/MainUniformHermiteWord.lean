import Paper7.MainUniformSignedLiteral
import Paper7.MainUniformHermiteOriginal

/-! The actual Hermite fraction is materialized at the common DAG width.
Both signed words are read from the original fixed interpolation machine. -/
noncomputable section
namespace Paper7.MainUniform.HermiteWord
open Postfix JetCompilation SignedLiteral NativeDfsControl NativeDfsControl.Files NativeBinary Numbers HermiteEmitter
open NativeHermiteMachine NativeHermiteMachine.Coefficients
open FinitePrecision (Word)

theorem bounds (q:Hermite.Query):2*(Hermite.denPair q).1.natAbs<2^Hermite.width q ∧ 2*(Hermite.denPair q).2.natAbs<2^Hermite.width q:=by
  let ns:=atFin q.Q (Hermite.mult q)
  let v:=heightExponent q.Q q.J q.Q
  have h:=magnitude (atFin q.Q Hermite.node) ns q.i (fun _=>le_refl q.J) q.Q (fun t=>Hermite.bit_height q.Q t.val t.isLt) q.j
  have avail:v+2≤Hermite.width q:=Nat.le_mul_of_pos_right (outputWidth q.Q q.J q.Q) (Nat.zero_lt_of_lt q.j.isLt)
  have words (z:ℤ) (inside:|z|≤(2:ℤ)^v):2*z.natAbs<2^Hermite.width q:=by
    have hz:z.natAbs≤2^v:=by exact_mod_cast ((Int.natCast_natAbs z) ▸ inside:((z.natAbs:ℕ):ℤ)≤2^v)
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide:0<2) avail)
    rw [pow_succ,pow_succ];have:=Nat.two_pow_pos v;omega
  exact ⟨words _ h.1,words _ h.2⟩
theorem width_pos (q:Hermite.Query):0<Hermite.width q:=by
  change 0<(heightExponent _ _ _+2)*q.J;exact Nat.mul_pos (Nat.succ_pos _) (Nat.zero_lt_of_lt q.j.isLt)

structure Entry where
  q : Hermite.Query
  W : ℕ
  room : Hermite.width q≤W
namespace Entry
def file (p:Entry):Files.Word:=pair (tally p.W) (Hermite.header p.q)
def literal (p:Entry):Arg:=arg p.W (Hermite.denPair p.q).1 (Hermite.denPair p.q).2
theorem ratio (p:Entry):Hermite.Layer.coefficient p.q=((Hermite.denPair p.q).1:ℚ)/(Hermite.denPair p.q).2 ∧ (Hermite.denPair p.q).2≠0:=by
  obtain ⟨num,den,nz,value⟩:=Hermite.rational p.q
  rw [num,den] at value;rw [den] at nz
  exact ⟨value,nz⟩
theorem widened (p:Entry):2*(Hermite.denPair p.q).1.natAbs<2^p.W ∧ 2*(Hermite.denPair p.q).2.natAbs<2^p.W:=by
  have h:=bounds p.q;have cap:=Nat.pow_le_pow_right (by decide:0<2) p.room;exact ⟨h.1.trans_le cap,h.2.trans_le cap⟩
theorem good (p:Entry) (B m:ℕ):LeafOK B p.W m p.literal:=SignedLiteral.legal _ _ _ _ _ p.widened.2 p.ratio.2
theorem value {S:Type} [CommRing S] [Algebra ℚ S] (p:Entry) (x:ℕ→S):atomValue p.W x p.literal=algebraMap ℚ S (Hermite.Layer.coefficient p.q):=by
  rw [literal,SignedLiteral.value _ _ _ _ p.widened.1 p.widened.2,p.ratio.1]

theorem computed:Computes file (fun p=>p.literal.file):=by
  let w:=fun p:Entry=>Hermite.width p.q
  let a:=fun p:Entry=>(Hermite.denPair p.q).1;let d:=fun p:Entry=>(Hermite.denPair p.q).2
  let l:=fun p=>encode (w p) (a p:Word (w p));let r:=fun p=>encode (w p) (d p:Word (w p))
  have raw:Computes file (Hermite.header∘q):=(copy file).computes.second
  have width:N file w:=raw.then_ (Hermite.width_.computes.reindex q)
  have large:N file W:=(copy file).computes.first
  have bytes:=raw.then_ (Hermite.computed.reindex q)
  have pieces:Computes file (fun p=>pair (l p) (r p)):=(width.both bytes).then_ (splitAt_ l r (fun p=>tally (w p)) (fun p=>by simp only [tally,List.length_replicate,l,encode_length])).computes
  have nn:=resize w W a (fun p=>width_pos p.q) (fun p=>(bounds p.q).1) width large pieces.first
  have dd:=resize w W d (fun p=>width_pos p.q) (fun p=>(bounds p.q).2) width large pieces.second
  exact SignedLiteral.arg_ nn dd
end Entry
end Paper7.MainUniform.HermiteWord
#print axioms Paper7.MainUniform.HermiteWord.Entry.computed
#print axioms Paper7.MainUniform.HermiteWord.Entry.value
