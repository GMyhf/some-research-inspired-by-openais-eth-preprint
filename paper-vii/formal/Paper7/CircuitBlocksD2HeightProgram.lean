import Paper7.CircuitBlocksD2HeightFields
import Paper7.CircuitBlocksD2OriginalProgram
import Paper7.NativeBinaryIntegerCodec

/-! The signed-integer input uses its ordinary sign and magnitude at each
original vertex. Its geometry and the individual honest height fields are
the only public data used to set the global reconstruction budget. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Heights
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.BareGraph NativeDfsLeaf.OwnerFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeJetInteger NativeJetBinaryPower
open scoped BigOperators

def signed (f:Entry g):Sign g:=fun i bits=>sign (f i bits)
def digits (f:Entry g):Magnitude g:=fun i bits=>binary (f i bits).natAbs
theorem decoded (f:Entry g):entries (signed f) (digits f)=f:=by
  funext i bits;exact canonical (f i bits)

def ports (j:Given) (σ:Fin j.g.E→Bool) (i:Fin (j.g.V+j.g.H)):Word:=
  (Query.mk (graph ⟨j.g,0,[]⟩).start.geom σ i).ports
def ask (j:Given) (σ:Fin j.g.E→Bool) (i:Fin (j.g.V+j.g.H)):Word:=
  Files.pair j.archive (Files.pair (CircuitEncoding.Code.field (7*(j.g.V+j.g.H)+24*j.g.E+1) i.val) (ports j σ i))
def RealEntries (j:Given) (f:Entry j.g) (D:Decider) (o:Fin D.k) (T W:ℕ):Prop:=
  ∀σ i,let z:=f i (ports j σ i)
    ∃t≤T,FileCall.Returns D o (Fields.word (ask j σ i)) (Fields.word (sign z::binary z.natAbs)) t W

theorem local_bound (j:Given) (f:Entry j.g) (b:∀σ i,(f i (ports j σ i)).natAbs≤2^(j.bounds i))
    (q:ℕ) (prime:q.Prime) (D:Decider) (o:Fin D.k) (T W:ℕ) (real_:RealEntries j f D o T W):
    OriginalEntries ⟨j.g,q,j.archive⟩ (signed f) (digits f) prime D o (budget j) T W:=by
  intro σ i;refine ⟨?_,real_ σ i⟩
  let z:=f i (ports j σ i)
  change (sign z::binary z.natAbs).length≤budget j
  rw [List.length_cons,binary_length]
  have each:j.bounds i≤∑i,j.bounds i:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  have strict:2^j.bounds i<2^(j.bounds i+1):=Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have small:z.natAbs.size≤j.bounds i+1:=Nat.size_le.mpr ((b σ i).trans_lt strict)
  unfold budget;omega

theorem item_same (j:Given):container (budget j) j.g j.archive=item j:=rfl

attribute [local irreducible] Batch.Measured.bare Fields.word NativeCRTIntegerFile.file network NativeIntegerMonomial.residue coefficient problem NativeDfsActive.Direct.Problem.valid NativeNetwork.contraction NativeIntegerMonomial.contraction FileCall.Returns
set_option maxHeartbeats 400000 in
theorem source_file (D:Decider) (o:Fin D.k):
    ∃Z:Decider,∃out:Fin Z.k,∃A e:ℕ,∀(j:Given) (f:Entry j.g) (T W:ℕ),
      (∀σ i,(f i (ports j σ i)).natAbs≤2^(j.bounds i))→RealEntries j f D o T W→
      let P:=A*((source j).length+1)^e
      ∃t≤(2^j.g.E+1)*P*(1+T),FileCall.Returns Z out (Fields.word (source j))
        (Fields.word (NativeCRTIntegerFile.file (budget j) (NativeNetwork.contraction (network j.g f)))) t (P+4096*W):=by
  obtain ⟨F,d,B,b,solve⟩:=direct_file D o
  obtain ⟨Z,out,K,k,send⟩:=forward prepared F d
  obtain ⟨G,h,size_⟩:=prepared.computes.size_bound
  have bill:PolyBound (fun n=>K*(n+1)^k+1+B*(2*(G*(n+1)^h)+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,price⟩:=bill;refine ⟨Z,out,A,e,?_⟩
  intro j f T W height raw
  let x:=(Batch.Measured.bare ∘ item) j;let N:=(source j).length;let P:=A*(N+1)^e
  let R:=2^j.g.E+1;let Q:=B*(x.length+budget j+1)^b;let H:=K*(N+1)^k
  have bound:(NativeNetwork.contraction (network j.g f)).natAbs≤2^(budget j):=by
    rw [←integer_value j.g f]
    apply NativeIntegerMonomial.printed_bound (value j.g f) j.bounds;intro i σ
    rw [actual_value (z:=⟨j.g,0,[]⟩)];unfold problem;exact height σ i
  have hb:(NativeNetwork.contraction (network j.g (entries (signed f) (digits f)))).natAbs≤2^(budget j):=by rwa [decoded]
  obtain ⟨t,ht,res⟩:=solve (budget j) j.g j.archive (signed f) (digits f) (budget j) T W hb
    (fun q _ prime _=>local_bound j f height q prime D o T W raw)
  rw [decoded f] at res
  rw [item_same] at res ht
  let y:=Fields.word (NativeCRTIntegerFile.file (budget j) (NativeNetwork.contraction (network j.g f)))
  have normalized:FileCall.Returns F d (Fields.word ((Batch.Measured.bare ∘ item) j)) y t (Q+4096*W):=res
  obtain ⟨u,hu,ok⟩:=send j y t (Q+4096*W) normalized
  have fmt:x.length=(j.g.E+(∑i,j.bounds i)+2+j.g.E+j.g.V+j.g.H+(Files.pair j.g.raw j.archive).length+
      (Files.pair j.g.raw j.archive).length+1)*8:=by
    dsimp only [x,Function.comp_apply];unfold Batch.Measured.bare Fields.bits item;rw [List.length_ofFn,Batch.original_length];rfl
  have budget_fit:budget j≤x.length:=by unfold budget;omega
  have file:x.length≤G*(N+1)^h:=size_ j
  have qfit:Q≤B*(2*(G*(N+1)^h)+1)^b:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by omega) b)
  have total:H+1+Q≤P:=(Nat.add_le_add_left qfit _).trans (price N)
  have pos:0<R*(1+T):=Nat.mul_pos (Nat.zero_lt_succ _) (by omega)
  have cheap:H+1≤R*(H+1)*(1+T):=by
    have x_:H+1≤(H+1)*(R*(1+T)):=Nat.le_mul_of_pos_right _ pos
    exact x_.trans_eq (by ring)
  have fund:=Nat.mul_le_mul_right (1+T) (Nat.mul_le_mul_left R total)
  have distribute:R*(H+1+Q)*(1+T)=R*(H+1)*(1+T)+R*Q*(1+T):=by ring
  rw [distribute] at fund
  change t≤R*Q*(1+T) at ht;change u≤H+1+t at hu
  exact ⟨u,by change u≤R*P*(1+T);omega,space_mono ok (show max H (Q+4096*W)≤P+4096*W by omega)⟩

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Heights
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Heights.local_bound
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Heights.source_file

