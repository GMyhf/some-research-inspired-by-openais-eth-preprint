import Paper7.NativeRationalD2Source
import Mathlib.Data.Rat.Lemmas

/-! The rational source offers a signed numerator and a positive denominator
on each legal port assignment. Common factors in that supplied pair are
allowed. Integer contraction over the unchanged graph computes the true
scaled rational residue used by reconstruction. -/
noncomputable section
namespace Paper7.NativeRationalD2
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.OwnerFile NativeDfsNetwork.PortWords
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeBinary NativeRational NativeRationalLocalProgram TruncatedProbeMenu NativeCauchy
open scoped BigOperators

def Given.spins (x:Given) (σ:Fin x.g.E→Bool) (i:Fin x.count):Files.Word:=
  rowEntry x.g.x x.g.y (fun _ bs=>bs) (fun _ bs=>bs) σ i

def Given.arity (x:Given) (i:Fin x.count):ℕ:=
  Fin.addCases (fun j=>freq x.g.x j.val) (fun j=>freq x.g.y j.val) i

def readPort {k:ℕ} (bs:Files.Word) (j:Fin k) := bs[j.val]?.getD false

theorem port_len (f:Fin n→Fin v) (i:Fin v) (σ:Fin n→Bool) : (word f i σ).length=freq f i.val := by
  rw [←fiber]
  let eq:Fin (NativePhysicalSlots.slots (incidents f i)).length ≃ {j:Fin n//f j=i}:=
    Equiv.ofBijective (edgeAt f i) ⟨(edge_strict f i).injective,edge_onto f i⟩
  simpa only [word,List.length_map,Fintype.card_fin] using Fintype.card_congr eq

theorem arity_spins (x:Given) (σ:Fin x.g.E→Bool) (i:Fin x.count):(x.spins σ i).length=x.arity i:=by
  refine Fin.addCases (fun v=>?_) (fun v=>?_) i
  · rw [Given.spins,rowEntry,Fin.addCases_left,left_ports,Given.arity,Fin.addCases_left];exact port_len .. 
  · rw [Given.spins,rowEntry,Fin.addCases_right,right_ports,Given.arity,Fin.addCases_right];exact port_len .. 

theorem actual_port (x:Given) (q:ℕ) (f:Entry x.g) (σ:Fin x.g.E→Bool) (i:Fin x.count):
    (Query.mk (problem ⟨x.g,q,x.source⟩ f).geom σ i).ports=x.spins σ i:=
  (combined_port (problem ⟨x.g,q,x.source⟩ f).geom (fun _ bs=>bs) σ i).symm

structure Problem where
  x:Given
  num:(i:Fin x.count)→(Fin (x.arity i)→Bool)→ℤ
  den:(i:Fin x.count)→(Fin (x.arity i)→Bool)→ℕ
  num_bound:∀i s,(num i s).natAbs≤2^(x.bounds i)
  positive:∀i s,0<den i s
  den_bound:∀i s,den i s≤2^(x.bounds i)

def Problem.a (p:Problem) (i:Fin p.x.count) (bs:Files.Word):=p.num i (readPort bs)
def Problem.d (p:Problem) (i:Fin p.x.count) (bs:Files.Word):=p.den i (readPort bs)
def Problem.rational (p:Problem) (i:Fin p.x.count) (bs:Files.Word):ℚ:=(p.a i bs:ℚ)/(p.d i bs:ℚ)
def Problem.Z (p:Problem):ℚ:=∑σ:Fin p.x.g.E→Bool,∏i,p.rational i (p.x.spins σ i)
def Problem.word (p:Problem) (i:Fin p.x.count) (bs:Files.Word):=NativeRationalLocalProgram.value p.x.P (p.x.bounds i) (p.a i bs) (p.d i bs)
def Problem.integer (p:Problem):Entry p.x.g:=fun i bs=>(p.word i bs).val
def Problem.sign (p:Problem):Sign p.x.g:=fun _ _=>false
def Problem.magnitude (p:Problem):Magnitude p.x.g:=fun i bs=>(BitStream.low p.x.P (p.word i bs).val []).reverse
def Problem.I (p:Problem):ℤ:=NativeIntegerMonomial.contraction (fun i σ=>p.integer i (p.x.spins σ i))
def Problem.result (p:Problem):ℤ×ℕ:=
  NativeRationalOutputFile.selected p.x.B p.x.H (NativeRationalIntegerFile.residue p.x.B p.x.H p.I)
def Problem.output (p:Problem):Files.Word:=NativeRationalRescale.result (wordWidth p.x.P) p.x.H p.result

theorem local_width (p:Problem) (i:Fin p.x.count):p.x.bounds i<p.x.P:=by
  have h:p.x.bounds i≤p.x.H:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  unfold Given.P NativeRationalOutputFile.precision;omega

theorem evaluated (p:Problem):NativeNetwork.contraction (network p.x.g (entries p.sign p.magnitude))=p.I:=by
  have uncode:entries p.sign p.magnitude=p.integer:=by
    funext i bs
    change NativeJetInteger.integer false ((BitStream.low p.x.P (p.word i bs).val []).reverse)=(↑(p.word i bs).val:ℤ)
    rw [NativeJetInteger.integer,NativeJetBinaryPower.padded_exact _ _ (ZMod.val_lt _)]
    simp
  rw [uncode,←integer_value];apply congrArg NativeIntegerMonomial.contraction;funext i σ
  rw [actual_value ⟨p.x.g,3,p.x.source⟩ p.integer i σ,actual_port]

theorem answer_small (p:Problem):p.I.natAbs<2^p.x.budget:=by
  have est:=NativeRational.temporary_integer_height (fun i σ=>p.integer i (p.x.spins σ i)) p.x.P
    (fun i σ=>(ZMod.val_lt (p.word i (p.x.spins σ i))).le)
  exact est.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

def Problem.localized (p:Problem):Base:=localizedContraction (fun i σ=>NativeRationalLocalProgram.localized (p.x.bounds i)
    (p.a i (p.x.spins σ i)) (p.d i (p.x.spins σ i)))

theorem image (p:Problem):rationalMap p.localized=((2^p.x.H:ℕ):ℚ)*p.Z:=by
  have eq (i:Fin p.x.count) (bs:Files.Word):
      rationalMap (NativeRationalLocalProgram.localized (p.x.bounds i) (p.a i bs) (p.d i bs))=
      (2:ℚ)^(p.x.bounds i)*p.rational i bs:=
    NativeRationalLocalProgram.localized_rational _ _ _ (p.positive i (readPort bs)) (p.den_bound i (readPort bs))
  simp only [Problem.localized,localizedContraction,map_sum,map_prod,Problem.Z,eq,Nat.cast_pow,Nat.cast_ofNat]
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro σ _
  rw [Finset.prod_mul_distrib,Given.H,←Finset.prod_pow_eq_pow_sum];rfl

theorem residue (p:Problem):(p.I:ZMod (2^p.x.P))=reduce p.x.P p.localized:=by
  apply integer_reduction
  intro i σ
  change ((↑(p.word i (p.x.spins σ i)).val:ℤ):ZMod (2^p.x.P))=_
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  exact local_reduction _ _ _ _ (p.positive _ _) (p.den_bound _ _)

theorem output_exact (p:Problem) (Hn:p.Z.num.natAbs≤2^p.x.B) (Hd:p.Z.den≤2^p.x.B):
    0<p.result.2*2^p.x.H ∧ (p.result.1:ℚ)/(p.result.2*2^p.x.H:ℕ)=p.Z:=by
  let q:=((2^p.x.H:ℕ):ℚ)*p.Z
  let R:=NativeRationalIntegerFile.residue p.x.B p.x.H p.I
  have h:=scaled_residue_valid p.x.B p.x.H p.x.P R p.localized p.Z Hn Hd (image p)
    (by change ((p.I:ZMod (2^p.x.P)).val:ZMod (2^p.x.P))=_;rw [ZMod.natCast_zmod_val];exact residue p)
  have chosen:=NativeRationalOutputFile.original_value p.x.B p.x.H R q.num q.den h
  refine ⟨chosen.1,chosen.2.trans ?_⟩
  rw [Rat.num_div_den];exact mul_div_cancel_left₀ p.Z (by exact_mod_cast (Nat.two_pow_pos p.x.H).ne')

end Paper7.NativeRationalD2
#print axioms Paper7.NativeRationalD2.output_exact
