import Paper7.NormalBarrierBinaryPathDigits
import Paper7.AlgebraSubdivision

/-! A single trial with the literal power basis. Replacing every physical wire
by two half-edges and one equality column preserves this same scalar. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath
open StatePath Fingerprint LiteralBasis Module QuadraticVerifier
open NativeNetwork SourceHost
open scoped BigOperators Classical
instance field_char (d:ℕ):CharP (FieldModulus.K d) 2:=
  charP_of_injective_algebraMap (algebraMap Bit _).injective 2
abbrev Seed (w:ℕ):=(Fin w→K w)×(Fin (degree w)→Bit)
abbrev Coins (w:ℕ):=(Fin w→Fin (n w+1)→Bool)×(Fin (degree w)→Bool)
def fair (w:ℕ):Coins w≃Seed w:=
  (Equiv.piCongrRight (fun _:Fin w=>(FieldModulus.encoding (n w)).chart)).prodCongr
    (Equiv.piCongrRight (fun _:Fin (degree w)=>SelectedIndex.bitEquiv))
theorem coin_count (w:ℕ):Fintype.card (Coins w)=2^((w+1)*degree w):=
  (Fintype.card_congr (fair w)).trans (fair_bits w)

variable {E S:Type} [Fintype E] [Fintype S] [DecidableEq S] {w:ℕ}
def graph (H:Host E S w) (q:Seed w):=BitPath.network H (B w) (enough_states w) (unitState w) (dual (B w) q.2) q.1
def value (H:Host E S w) (q:Seed w):=contract (graph H q) (Fin.elim0:Fin 0→Bit)
theorem root (H:Host E S w) (distinct:Function.Injective H.wire) (q:Seed w):
    value H q=dual (B w) q.2 (contract H q.1):=
  BitPath.binaryRoot H distinct (B w) (enough_states w) (unitState w) (LiteralBasis.basis_one w) _ _
def hits (H:Host E S w):Finset (Seed w):=Finset.univ.filter (fun q=>value H q≠0)
def misses (H:Host E S w):Finset (Seed w):=Finset.univ.filter (fun q=>value H q=0)
theorem noHit (H:Host E S w) (distinct:Function.Injective H.wire) (none_:∀A,(extensions H A).card=0) (q:Seed w):
    value H q=0:=by rw [root H distinct,no_false_hit H none_,map_zero]
theorem chance (H:Host E S w) (distinct:Function.Injective H.wire) (W:Finset (Finset (Fin w))) (yes:W.Nonempty)
    (odd:∀A∈W,Odd (extensions H A).card) (no:∀A∉W,(extensions H A).card=0):
    Fintype.card (Seed w)≤4*(hits H).card ∧
      2*(Fintype.piFinset (fun _:Fin 3=>misses H)).card<Fintype.card (Fin 3→Seed w):=by
  have cap:2*w≤Fintype.card (K w):=by rw [field_card];exact (Nat.le_succ _).trans (room_for_weights w)
  have eq_:hits H=trials H (B w):=by simp only [hits,trials,root H distinct]
  have one:=quarter H (B w) W yes odd no cap
  rw [←eq_] at one
  exact ⟨one,three_trials (misses H) (hits H) (by
    simpa [misses,hits] using Finset.filter_card_add_filter_neg_card_eq_card (s:=(Finset.univ:Finset (Seed w))) (fun q=>value H q=0)) one⟩

def halfOwner (H:Host E S 0) (x:E×Bool):S:=H.endpt x.1 x.2
def halfTable (H:Host E S 0) (v:S) (ps:{e:E×Bool//halfOwner H e=v}→Bool):Bit:=
  if H.table v (fun e b h=>ps ⟨(e,b),h⟩) then 1 else 0
def subdivided (H:Host E S 0):Net Bit:=SourceHost.subdivide (halfOwner H) (halfTable H)
theorem subdivide_value (H:Host E S 0):
    contraction (subdivided H)=contract H (Fin.elim0:Fin 0→Bit):=by
  rw [subdivided,subdivision,SourceHost.original,Fingerprint.contract]
  apply Finset.sum_congr (by ext;simp)
  intro y _;apply Finset.prod_congr (by ext;simp)
  intro s _
  change (if H.table s (localBit H.endpt y s) then (1:Bit) else 0)=_
  rw [Fingerprint.entry];simp
theorem subdivided_root (H:Host E S w) (distinct:Function.Injective H.wire) (q:Seed w):
    contraction (subdivided (graph H q))=dual (B w) q.2 (contract H q.1):=
  (subdivide_value _).trans (root H distinct q)

end Paper7.NormalBarrier.BinaryPath
#print axioms Paper7.NormalBarrier.BinaryPath.chance
#print axioms Paper7.NormalBarrier.BinaryPath.subdivided_root
