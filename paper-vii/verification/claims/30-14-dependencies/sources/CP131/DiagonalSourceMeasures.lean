import Paper7.AlgebraPermissionIndexedFile
import Paper7.CircuitBlocksBoundaryPlainPlan
import Paper7.CircuitBlocksBoundaryRawHeaders
import Paper7.NativeGraphRawFrame
import Paper7.AlgebraPermissionDiagonalOrder

/-! One actual CP131 binary machine derives the variable, clause and occurrence
counts from the canonical signed file and prints those measurements together
with all of its original bytes. No occurrence or unused-variable list is input. -/
namespace Paper7.CP131.DiagonalMeasure
open DefinitionalCNF PermissionIndexedFile PermissionDiagonalOrder CircuitEncoding NativeBinary
open CircuitBlocks.Boundary.Emit CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionExposedPublicPowers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat Public
open NativeGraphQuery PermissionBareRecordRelation QuadraticVerifier.RankReduction.Physical.GateQueries

def dims (V M H L : Term d) : Fin 4→Term d := ![V,M,H,L]

def package (V M H L : Term d) : Plan d := NativeGraphFrame.frame (by decide : 4≤252)
  (fun i=>NativeGraphFrame.unary (by decide) i (dims V M H L i)) (interval (.constant 0) L)

def sourceLength (B M H : Term d) :=
  (((Term.constant 3).times B).plus (.constant 1)).plus (M.plus (H.times (B.plus (.constant 2))))

def countHits (L B V M : Term d) : Plan d :=
  bind_ (succT L) (.pure_ (.eq (sourceLength B.up M.up index) L.up))
    (package V.up M.up index L.up)

def firstNumbers (L B : Term d) : Plan d :=
  bindField (powerBase L) L (succT B) B
    (bindField (powerBase L.up) L.up ((succT B).plus B).up B.up
      (countHits L.up.up B.up.up index.up index))

def forward (L : Term d) : Plan d :=
  .guard_ (.not (.pure_ (.eq L (.constant 0))))
    (bindUnary L (.constant 0) (firstNumbers L.up index))

def argument {n : Nat} (F : CNF (Fin n)) : Input :=
  RawFamily.binarySource (by decide : 4≤252) ![n,F.length,total F,(write F).length] (write F)

private theorem bitsFromFile {n : Nat} (F : CNF (Fin n)) (m : Int→Bool)
    (keep : agree (write F).length m (memory (write F))) :
    let B := width n F.length
    ResidueHeaders.Header m 0 B ∧ view m (B+1) B=Code.field B n ∧
    view m (B+1+B) B=Code.field B F.length ∧ view m 0 (write F).length=write F := by
  let B := width n F.length
  let bands := [Fields.unary B, Code.field B n, Code.field B F.length, clauses B F]
  have same : bands.flatten=write F := by simp [bands,B,Fields.unary,PermissionIndexedFile.write,List.append_assoc]
  have all : view m 0 (write F).length=write F :=
    (view_stable 0 _ (write F).length _ _ keep (by omega)).trans (memory_view _)
  have split := ResidueSegments.separated m 0 bands (by rw [same];exact all)
  simp only [bands,List.map_cons,List.map_nil,ResidueSegments.parts,List.cons.injEq,and_true,
    ResidueSegments.unary_length,Code.field_length,Nat.zero_add] at split
  exact ⟨split.1,split.2.1,split.2.2.1,all⟩

private theorem countFromBytes {n : Nat} (F : CNF (Fin n)) (L B V M : Term d) (v : Fin d→Nat)
    (m : Int→Bool) (C U : Nat) (leq : L.eval v=(write F).length) (be : B.eval v=width n F.length)
    (ve : V.eval v=n) (me : M.eval v=F.length) (individually : n≤(write F).length)
    (enough : L.eval v+1≤U) (space : L.eval v≤C) (whole : view m 0 (write F).length=write F) :
    text_ U m C (countHits L B V M) v=Fields.bits (argument F) := by
  let h := total F
  let b := width n F.length
  let l := (write F).length
  have sz : l=3*b+1+F.length+h*(b+2) := PermissionIndexedFile.length F
  have h0 : h≤h*(b+2) := Nat.le_mul_of_pos_right _ (by omega)
  have hl : h< (succT L).eval v := by change h<L.eval v+1;change L.eval v=l at leq;omega
  have chosen (j : Nat) (hj : j<(succT L).eval v) :
      (Rel.pure_ (.eq (sourceLength B.up M.up index) L.up)).holds (extend v j) m C ↔ j=h := by
    change (sourceLength B.up M.up index).eval (extend v j)=L.up.eval (extend v j) ↔ j=h
    simp only [sourceLength,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,index_value]
    rw [leq,be,me]
    change 3*b+1+(F.length+j*(b+2))=l ↔ j=h
    constructor
    · intro same
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0<b+2) (by omega)
    · rintro rfl;omega
  have use := bound_choice (succT L) _ (package V.up M.up index L.up) v m C U h hl enough chosen
  unfold countHits
  rw [use]
  let z := extend v h
  have vals : (fun i=>(dims V.up M.up index L.up i).eval z)=(![n,F.length,h,l] : Fin 4→Nat) := by
    funext i
    fin_cases i
    · exact (Term.lifted ..).trans ve
    · exact (Term.lifted ..).trans me
    · exact index_value ..
    · exact (Term.lifted ..).trans leq
  have fit : ∀i,(dims V.up M.up index L.up i).eval z≤U := by
    intro i;rw [show _=_ from congrFun vals i];fin_cases i <;> first | exact individually.trans (by omega) | change h≤U;omega | change l≤U;omega | change F.length≤U;omega
  have field := NativeGraphFrame.framed (by decide:4≤252) (dims V.up M.up index L.up) (interval (.constant 0) L.up) z m C U fit
  have payload := interval_ (.constant 0) L.up U z m C (by rw [show L.up.eval z=L.eval v from Term.lifted ..];omega)
    (by change 0+L.up.eval z≤C;rw [Nat.zero_add,show L.up.eval z=L.eval v from Term.lifted ..];exact space)
  rw [show L.up.eval z=(write F).length from (Term.lifted ..).trans leq] at payload
  change text_ U m C (interval (.constant 0) L.up) z=view m 0 (write F).length at payload
  rw [payload,whole,vals] at field
  exact field

private theorem numbersFromBytes {n : Nat} (F : CNF (Fin n)) (L B : Term d) (v : Fin d→Nat)
    (m : Int→Bool) (C U : Nat) (leq : L.eval v=(write F).length) (be : B.eval v=width n F.length)
    (individually : n≤(write F).length) (enough : L.eval v+1≤U) (space : L.eval v+L.eval v+2≤C)
    (grid : Powers m ((powerBase L).eval v) (L.eval v) C)
    (nval : view m (B.eval v+1) (B.eval v)=Code.field (B.eval v) n)
    (mval : view m (B.eval v+1+B.eval v) (B.eval v)=Code.field (B.eval v) F.length)
    (whole : view m 0 (write F).length=write F) :
    text_ U m C (firstNumbers L B) v=Fields.bits (argument F) := by
  have bound := PermissionIndexedFile.length F
  have room : n+F.length+1≤2^(B.eval v) := by rw [be];exact Nat.le_pow_clog (by decide) _
  let z := extend v n
  have second : (((succT B).plus B).up).eval z=B.eval v+1+B.eval v := Term.lifted ..
  have g2 : Powers m ((powerBase L.up).eval z) (L.up.eval z) C := by simpa only [z,power_base,Term.lifted] using grid
  unfold firstNumbers
  rw [field_bind (powerBase L) L (succT B) B _ v m C U n grid (by omega) (leq ▸ individually) enough
    (by change B.eval v+1+B.eval v≤C;omega) (by omega) nval]
  rw [field_bind (powerBase L.up) L.up ((succT B).plus B).up B.up _ z m C U F.length g2
    (by rw [show B.up.eval z=B.eval v from Term.lifted ..,show L.up.eval z=L.eval v from Term.lifted ..];omega)
    (by rw [show L.up.eval z=L.eval v from Term.lifted ..];omega)
    (by rw [show L.up.eval z=L.eval v from Term.lifted ..];exact enough)
    (by rw [second,show B.up.eval z=B.eval v from Term.lifted ..];omega)
    (by rw [show B.up.eval z=B.eval v from Term.lifted ..];omega)
    (by rw [second,show B.up.eval z=B.eval v from Term.lifted ..];exact mval)]
  apply countFromBytes F _ _ _ _ _ m C U
  · simpa only [z,Term.lifted] using leq
  · simpa only [z,Term.lifted] using be
  · simp only [z,Term.lifted,index_value]
  · rw [index_value]
  · exact individually
  · simpa only [z,Term.lifted] using enough
  · simp only [z,Term.lifted];omega
  · exact whole

/-- The ordinary machine gets only the raw signed file. On [] it physically
prints the empty rejection marker. It preserves unused declared variables. -/
theorem ordinary : ∃D:Decider, ∃o:Fin D.k, ∃f:Input→Input, ∃A e:Nat,
    PrintsWithin D o f (fun n=>A*(n+1)^e) ∧ f (Fields.word [])=Fields.word [] ∧
    ∀ {n:Nat} (F:CNF (Fin n)),n≤(write F).length → f (Fields.word (write F))=argument F := by
  let L : Term 1 := .var 0
  let a := powerBase L
  let cap := top a L
  obtain ⟨D,o,f,A,e,steps,bytes⟩ := plain_plan (family a L) (forward L) (succT L) cap
  refine ⟨D,o,f,A,e,steps,?_,?_⟩
  · have empty := bytes (Fields.word []) (by change 0<0+1;decide)
    simp only [forward,text_,Rel.holds,Test.holds] at empty
    rw [if_neg (fun bad=>bad rfl)] at empty
    exact (Fields.word_bits _).symm.trans (congrArg Fields.word empty)
  · intro n F individually
    let ys := write F
    let z := fun _:Fin 1=>ys.length
    let mid := rows 0 (memory ys) ((family a L).rows z)
    have lv : L.eval z=ys.length := rfl
    have fin := bytes (Fields.word ys) (show 0<L.eval z+1 from Nat.succ_pos _)
    rw [Fields.bits_word] at fin
    change Fields.bits (f (Fields.word ys))=text_ ((succT L).eval z) mid (cap.eval z) (forward L) z at fin
    obtain ⟨grid,keep⟩ := power_grid a L z (memory ys)
    have data_ := bitsFromFile F mid (fun i hi=>keep _ (by change i<ys.length at hi;rw [show a=powerBase L from rfl,power_base,lv];omega))
    obtain ⟨header,nval,mval,whole⟩ := data_
    have sz := PermissionIndexedFile.length F
    change ys.length=_ at sz
    have space : L.eval z+L.eval z+2≤cap.eval z := by change a.eval z≤a.eval z+_;omega
    have seen := unary_bind L (.constant 0) (firstNumbers L.up index) z mid (cap.eval z) ((succT L).eval z) (width n F.length) header (by omega) (by rfl) (by change 0+L.eval z<_;omega)
    have nxt := numbersFromBytes F L.up index (extend z (width n F.length)) mid (cap.eval z) ((succT L).eval z)
      ((Term.lifted ..).trans lv) (index_value ..) individually (by rw [Term.lifted];rfl)
      (by rw [Term.lifted];exact space) (by simpa only [a,power_base,Term.lifted] using grid)
      (by simpa only [index_value] using nval) (by simpa only [index_value] using mval) whole
    have good : L.eval z ≠ 0 := by omega
    have final := fin
    simp only [forward,text_,Rel.holds,Test.holds] at final
    have test : ¬ L.eval z=(Term.constant 0).eval z := good
    rw [if_pos test,seen,nxt] at final
    exact (Fields.word_bits _).symm.trans ((congrArg Fields.word final).trans (Fields.word_bits _))

end Paper7.CP131.DiagonalMeasure
#print axioms Paper7.CP131.DiagonalMeasure.ordinary
