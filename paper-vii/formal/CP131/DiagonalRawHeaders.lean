import Paper7.AlgebraPermissionLucasDiagonalFee
import Paper7.AlgebraPermissionDiagonalCensus
import Paper7.AlgebraPermissionIndexedFile
import Paper7.CircuitLanguageDecoderSession

/-! Executable full return-header production from the original signed indexed
CNF. Numerals are derived from fields and literal records. The accepted file
is canonical, consumes the entire input, has clauses of width at most three,
and charges declared variables by the input length. -/
namespace Paper7.CP131.DiagonalRaw
open DefinitionalCNF CNFCloning SourceFormula PermissionDiagonalGeometry PermissionDiagonalOriginal
open PermissionDiagonalSource PermissionDiagonalOrder PermissionUniversalAugmentedSize
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages


structure Header where
  width : Nat
  d : Nat
  twos : Nat
  threes : Nat
  fives : Nat
  oldOccurrences : Nat
  declared : Nat
  deriving DecidableEq, Repr

def Header.dims (hdr : Header) := PermissionLucasFile.dimensions (hdr.width-1) hdr.d hdr.twos
  hdr.threes hdr.fives 0 hdr.oldOccurrences hdr.declared

def Header.pack (hdr : Header) (bits : List Bool) : Input :=
  WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily.binarySource (by decide:8≤252) hdr.dims bits

/-- This arithmetic uses measured source counts and only public parameters. -/
def measure (n m h p H dt : Nat) (full : Bool) : Header :=
  let clonedVars := n+h
  let clonedClauses := m+clonedVars
  let clonedHits := h+2*clonedVars
  let bank := (clonedHits*(n+1)+1)/2
  let augmentedHits := clonedHits+4*bank
  let augmentedSize := clonedVars+clonedClauses+5*bank
  let edgeCount := 2*augmentedHits
  let logWidth := PermissionDiagonalSchedule.width augmentedSize edgeCount
  let mass := PermissionUniversalSchedule.mass (PermissionDiagonalSchedule.lam augmentedSize edgeCount)
  let w := p+8*H*dt+8*mass*(logWidth+1)
  let spare := augmentedHits-clonedHits*(n+2)
  let baseThree := mass/128-2*augmentedHits-spare
  ⟨w,n+2,augmentedHits+spare,(if full then 63*(mass/128)+baseThree else baseThree),spare,clonedHits,n⟩

def fromSigned (xs : List Bool) (p H dt : Nat) (full : Bool) : Option Header := do
  let (⟨n,F⟩,rest) ← PermissionIndexedFile.parse xs
  if rest.isEmpty && decide (n≤xs.length) && F.all (fun c=>decide (c.length≤3)) && (PermissionIndexedFile.write F==xs) then
    return measure n F.length (total F) p H dt full
  else none

/-- A supplied reply consists solely of the returned bits, with no geometric
header. The ambient function writes every token of the Lucas ABI. -/
def replyFile (xs ys : List Bool) (p H dt : Nat) (full : Bool) : Option Input := do
  let hd ← fromSigned xs p H dt full
  if ys.length=hd.width then return hd.pack ys else none

theorem parsed {n : Nat} (F : CNF (Fin n)) (p H dt : Nat) (full : Bool)
    (vars : n≤(PermissionIndexedFile.write F).length) (three : ∀c∈F,c.length≤3) :
    fromSigned (PermissionIndexedFile.write F) p H dt full=some (measure n F.length (total F) p H dt full) := by
  have input := PermissionIndexedFile.read F []
  rw [List.append_nil] at input
  simp [fromSigned,input,vars]
  exact three

theorem strictInput {xs : List Bool} {p H dt : Nat} {b : Bool} {hd : Header}
    (got : fromSigned xs p H dt b=some hd) :
    ∃ (n : Nat) (F : CNF (Fin n)), xs=PermissionIndexedFile.write F ∧
      n≤xs.length ∧ (∀c∈F,c.length≤3) ∧ hd=measure n F.length (total F) p H dt b := by
  unfold fromSigned at got
  cases h : PermissionIndexedFile.parse xs with
  | none => simp [h] at got
  | some item =>
    rcases item with ⟨⟨n,F⟩,rem⟩
    simp only [h,bind,Option.bind_some] at got
    split at got
    · rename_i test
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq,List.isEmpty_iff] at test
      exact ⟨n,F,test.2.symm,test.1.1.2,test.1.2,(Option.some.inj got).symm⟩
    · contradiction

private theorem cloneTotals {n : Nat} (F : CNF (Fin n)) :
    Fintype.card (Clone F)=n+total F ∧ (encode F).length=F.length+(n+total F) ∧
    total (encode F)=total F+2*(n+total F) := by
  classical
  have vars : Fintype.card (Clone F)=n+total F := by simpa [total] using clone_card F
  have original : total (CNFCloning.source F)=total F := by
    simp [total,CNFCloning.source,List.map_ofFn,Function.comp_def,List.ofFn_getElem_eq_map]
  have edges : total (cycle F)=2*Fintype.card (Clone F) := by
    simp [total,cycle,List.map_ofFn,Function.comp_def,List.ofFn_const,Nat.mul_comm]
  refine ⟨vars,by simp [CNFCloning.encode,CNFCloning.source,cycle,vars],?_⟩
  change ((CNFCloning.source F++cycle F).map List.length).sum=_
  rw [List.map_append,List.sum_append]
  change total (CNFCloning.source F)+total (cycle F)=_
  rw [original,edges,vars]

noncomputable def actual {n : Nat} (F : CNF (Fin n)) (p H dt : Nat) (full : Bool) : Header :=
  let G := encode F
  let j := n+1
  let w := sourceWidth G j p H dt
  ⟨w,n+2,k₀ G j,(if full then PermissionDiagonalProbe.exterior G j w+b₃ G j w else b₃ G j w),
    b₅ G j,old G,n⟩

/-- Each executable field is identified with the count on the physical
augmented layout, including the whole-probe exterior group price. -/
theorem exactHeader {n : Nat} (F : CNF (Fin n)) (p H dt : Nat) (full : Bool) :
    measure n F.length (total F) p H dt full=actual F p H dt full := by
  classical
  let G0 := encode F
  let j := n+1
  let v := n+total F
  let h := total F+2*v
  let bank := (h*j+1)/2
  let hits := h+4*bank
  let nodes := v+(F.length+v)+5*bank
  let mass := PermissionUniversalSchedule.mass (PermissionDiagonalSchedule.lam nodes (2*hits))
  let width := PermissionDiagonalSchedule.width nodes (2*hits)
  let w := sourceWidth G0 j p H dt
  obtain ⟨vs,cls,tot⟩ := cloneTotals F
  have count : old G0=h := (measured G0).trans tot
  have bankEq : PermissionDiagonalGeometry.bank G0 j=bank := by
    change (total G0*j+1)/2=_;rw [show total G0=h from tot]
  have hitEq : Fintype.card (Position (G G0 j))=hits := by
    rw [PermissionDiagonalPorts.positions,show Fintype.card (Position G0)=h from count,bankEq]
  have tEq : total (G G0 j)=hits := (measured _).symm.trans hitEq
  have sz : s₁ G0 j=nodes := by change Fintype.card (Clone F)+G0.length+5*(PermissionDiagonalGeometry.bank G0 j)=_;rw [vs,show G0.length=F.length+v from cls,bankEq]
  have mm : m₁ G0 j=2*hits := by unfold m₁;rw [tEq]
  have ma : mass_ G0 j=mass := by change PermissionUniversalSchedule.mass (PermissionDiagonalSchedule.lam _ _)=_;rw [sz,mm]
  have wd : order_ G0 j+2=width := (span G0 j).trans (by rw [sz,mm])
  have realWidth : w=p+8*H*dt+8*mass*(width+1) := by
    change p+8*H*dt+8*mass_ G0 j*(order_ G0 j+2+1)=_;rw [ma,wd]
  have pairs := paired G0 j
  have selected : Fintype.card (Keep G0 j)=h*(n+2) := by
    rw [Fintype.card_prod,Fintype.card_fin,show Fintype.card (Position G0)=h from count]
  have spare : b₅ G0 j=hits-h*(n+2) := by
    change Fintype.card (PermissionDiagonalGeometry.Spare G0 j)=_;rw [selected,hitEq] at pairs;omega
  have twos : k₀ G0 j=hits+(hits-h*(n+2)) := by
    change Fintype.card (Position (G G0 j))+b₅ G0 j=_;rw [hitEq,spare]
  have threes := PermissionDiagonalCensus.three_count G0 j w
  rw [ma,hitEq,spare] at threes
  have ext := PermissionDiagonalCensus.all_other G0 j w
  rw [ma] at ext
  change (⟨p+8*H*dt+8*mass*(width+1),n+2,hits+(hits-h*(n+2)),_,hits-h*(n+2),h,n⟩:Header)=
    ⟨w,n+2,k₀ G0 j,if full then PermissionDiagonalProbe.exterior G0 j w+b₃ G0 j w else b₃ G0 j w,b₅ G0 j,old G0,n⟩
  rw [twos,spare,count,threes,ext,realWidth]

end Paper7.CP131.DiagonalRaw
#print axioms Paper7.CP131.DiagonalRaw.parsed
#print axioms Paper7.CP131.DiagonalRaw.strictInput
#print axioms Paper7.CP131.DiagonalRaw.exactHeader
