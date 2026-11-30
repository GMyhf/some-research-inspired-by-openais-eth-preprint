import Paper7.NormalBarrierFieldModulus
import Paper7.NormalBarrierFieldParameters

/-! A single real preprocessing call prints the first defining modulus
at the literal original degree. The entire candidate/divisor scan,
including the degree computation and output, is polynomial in s+w. -/
noncomputable section
namespace Paper7.NormalBarrier.FieldParameters
set_option maxHeartbeats 1200000
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def Input.modulus (p : Input) := FieldModulus.file (p.e-1)

theorem degree_pred (p : Input) : p.e-1+1=p.e := Nat.sub_add_cancel (positive p.s p.w)

theorem modulus_bytes (p : Input) : p.modulus.length=p.e := by
  rw [Input.modulus,FieldModulus.file,NativeDfsLeaf.MaskFile.size,degree_pred]

theorem preprocessing_computes : Computes Input.source Input.modulus := by
  obtain ⟨D,o,A,a,scan⟩:=FieldModulus.actual_scan
  obtain ⟨Z,z,C,c,wrap⟩:=callback degree_file (fst_ Input.modulus Input.source) D o
  obtain ⟨H,l,size⟩:=degree_file.size_bound
  let dim:=fun n:ℕ=>H*(n+1)^l
  let step:=fun n:ℕ=>A*(dim n+1)^a
  let pre:=fun n:ℕ=>C*(n+dim n+1)^c
  let work:=fun n:ℕ=>(4*(n+2))^8*step n
  have poly:PolyBound (fun n=>pre n+work n+step n) := by
    have pd:PolyBound dim:=⟨H,l,fun _=>le_rfl⟩
    have ps:PolyBound step:=(PolyBound.constant A).mul ((pd.add (PolyBound.constant 1)).pow a)
    have pp:PolyBound pre:=(PolyBound.constant C).mul
      (((PolyBound.identity.add pd).add (PolyBound.constant 1)).pow c)
    have pw:PolyBound work:=(((PolyBound.constant 4).mul
      (PolyBound.identity.add (PolyBound.constant 2))).pow 8).mul ps
    exact (pp.add pw).add ps
  obtain ⟨B,b,total⟩:=poly
  refine ⟨Z,z,B,b,?_⟩;intro p
  let n:=p.source.length
  have dims:p.e≤dim n:=by simpa only [tally,List.length_replicate] using size p
  have original:p.s+p.w≤n:=by
    dsimp [n,Input.source]
    simp only [NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
    omega
  have de:=degree_pred p
  have de2:p.e-1+2=p.e+1:=by omega
  obtain ⟨t,clock,done_⟩:=scan (p.e-1)
  rw [de,de2] at clock done_
  obtain ⟨u,spent,returned⟩:=wrap p t (A*(p.e+1)^a) done_
  have stepBound:A*(p.e+1)^a≤step n:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) _)
  have preBound:C*(p.source.length+p.modulus.length+1)^c≤pre n:=by
    rw [modulus_bytes]
    exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by change n+p.e+1≤n+dim n+1;omega) _)
  have trialsBound:2^(p.e+p.e/2)≤(4*(n+2))^8 :=
    (trials p.s p.w).trans (Nat.pow_le_pow_left (by omega) _)
  have main:t≤work n:=clock.trans (Nat.mul_le_mul trialsBound stepBound)
  have cap:=total n
  change pre n+work n+step n≤B*(n+1)^b at cap
  refine ⟨u,?_,space_mono returned ?_⟩
  · change u≤B*(n+1)^b
    change u≤C*(p.source.length+p.modulus.length+1)^c+t at spent
    omega
  · change C*(p.source.length+p.modulus.length+1)^c+A*(p.e+1)^a≤B*(n+1)^b
    omega

theorem preprocessing : Prints Input.source Input.modulus := Capped.totalize preprocessing_computes

theorem original_field (p : Input) :
    (FieldModulus.lifted (p.e-1)).Monic ∧
    (FieldModulus.lifted (p.e-1)).natDegree=p.e ∧
    Irreducible ((FieldModulus.lifted (p.e-1)).map PermissionCoordinateUnramified.red) ∧
    Fintype.card (FieldModulus.K (p.e-1))=2^p.e := by
  exact ⟨FieldModulus.lifted_monic _,(FieldModulus.degree _).trans (degree_pred p),
    FieldModulus.irreducible _,(FieldModulus.cardinality _).trans (by rw [degree_pred])⟩

end Paper7.NormalBarrier.FieldParameters
#print axioms Paper7.NormalBarrier.FieldParameters.preprocessing
#print axioms Paper7.NormalBarrier.FieldParameters.original_field
