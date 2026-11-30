import Paper7.WilliamsIKWProtocolPadded
import Paper7.NativeValueCNFRootReduction

/-! The raw tableau checker is compiled and then converted by the ordinary
named-circuit printer into the canonical one-namespace width-three CNF.
Both conversions run before the integer sum-check. -/
noncomputable section
namespace Paper7.WilliamsIKW.SumCheck.Compact
open WilliamsHierarchy WilliamsTableau CircuitLanguages CircuitLanguages.Preparation CountCompiler ReductionLanguages
open CircuitEncoding DefinitionalCNF NativeDfsControl NativeDfsControl.Files NativeValueOracle MainUniform Numbers
def circuit (V : ReductionLanguages.Verifier) (I : Instance) := ExactWidth.instance_ V (CircuitLanguages.Fields.word I.source) (I.h+I.d)
theorem positive (I : Instance) : 0<I.h+I.d := by unfold Instance.h Instance.d; omega
def convert (S : GlobalParityNamedRequest.Source) : CNFPad.Job :=
  let J := GlobalParityNamedRequest.ready S.circ S.positive
  ⟨J.vars, J.f, J.arity⟩
def named (V : ReductionLanguages.Verifier) (I : Instance) : GlobalParityNamedRequest.Source :=
  ⟨I.h+I.d,circuit V I,positive I,NativeValueOracle.FixedDensity.free_small (CountCompiler.target V (CircuitLanguages.Fields.word I.source) (I.h+I.d))⟩
def job (V : ReductionLanguages.Verifier) (I : Instance) : CNFPad.Job := convert (named V I)
def expr (q : CNFPad.Job) := clauses_ Fin.val q.F
theorem gate_to_file (V : ReductionLanguages.Verifier) :
    Computes Instance.source (fun I => Code.write (circuit V I)) := by
  let s := Instance.source
  let w := fun I : Instance => I.h+I.d
  let args := fun I : Instance => CircuitLanguages.Fields.natField (w I)++I.source
  have orig : Computes s (Instance.source∘id) := (copy s).computes
  have dim : N s w := plus (Access.hSize orig) (Access.dSize orig)
  have prep : Computes s args := (NativeValueOracle.numbered (Capped.totalize dim)).computes.append (copy s).computes
  obtain ⟨P,o,A,e,compile⟩ := WilliamsTableau.raw_compiler V
  apply prep.then_
  refine ⟨P,o,A*3^e,e,?_⟩; intro I
  obtain ⟨k,ht,ok⟩ := (compile (CircuitLanguages.Fields.word I.source) (w I)).1
  have size : w I≤I.source.length+1 := by simp only [w,Instance.h,Instance.d,Instance.source,
    NativeDfsLeaf.Product.pair_size,tally,List.length_replicate];omega
  have src : I.source.length≤(args I).length := by simp only [args,List.length_append];omega
  have fit : I.source.length+w I+2≤3*((args I).length+1) := by omega
  have max_ := Nat.mul_le_mul_left A (Nat.pow_le_pow_left fit e)
  rw [mul_pow,←Nat.mul_assoc] at max_
  have eq_ : ExactWidth.request (CircuitLanguages.Fields.word I.source) (w I)=CircuitLanguages.Fields.word (args I) := by
    unfold ExactWidth.request;rw [CircuitLanguages.Fields.bits_word]
  rw [eq_] at ok
  exact ⟨k,ht.trans max_,space_mono (FileCall.from_clock _ _ _ _ _ ok) (ht.trans max_)⟩
theorem converted : Prints (fun I:GlobalParityNamedRequest.Source=>Code.write I.circ) (fun I=>CNFPad.raw (convert I)) := by
  obtain ⟨M,o,f,A,e,clock,printed⟩:=PermissionFixedIndexedPrinter.original
  refine ⟨M,o,f,A,e,clock,?_⟩; intro I
  simpa only [PermissionFixedRecordBytes.input,List.append_nil,convert,CNFPad.raw,GlobalParityNamedRequest.ready] using
    printed I.n I.circ I.positive [] (by simp) (by simpa only [PermissionFixedRecordBytes.input,List.append_nil] using I.fits)

theorem physical (V : ReductionLanguages.Verifier) : Computes Instance.source (fun I=>CNFPad.raw (job V I)) :=
  (gate_to_file V).then_ (converted.computes.reindex (named V))

theorem boolean (q : CNFPad.Job) (bs : List Bool) : atBits (expr q) [] bs =
    bit (q.F.all (clauseValue (assignment Fin.val bs))) := cnf_eval _ _ _

theorem values (q : CNFPad.Job) {R : ℕ} (fits : q.n≤R) :
    total (expr q) [] R=0 ↔ ¬∃a:Fin q.n→Bool, Holds q.F a := by
  have pos (bs : List Bool) (_:bs.length=R) : 0≤atBits (expr q) [] bs := by
    rw [boolean]; unfold bit; split <;>decide
  rw [total,count_zero _ _ pos]
  constructor
  · rintro no_ ⟨a,ok⟩
    let bs:=List.ofFn a++List.replicate (R-q.n) false
    have len : bs.length=R := by simp only [bs,List.length_append,List.length_ofFn,List.length_replicate];omega
    have addr : assignment Fin.val bs = a := by
      funext j
      simp only [assignment, bs, List.getElem?_append_left (show j.val<(List.ofFn a).length from List.length_ofFn ▸ j.isLt),
        List.getElem?_ofFn, dif_pos j.isLt, Option.getD_some]
    have out:=no_ bs len
    rw [boolean,addr,List.all_eq_true.mpr ok] at out
    exact (by decide : bit true≠0) out
  · intro bad bs _; rw [boolean];unfold bit;split
    · next yes=>exact (bad ⟨_,List.all_eq_true.mp yes⟩).elim
    · rfl

theorem existence {A B : Type} [Finite A] [Finite B] {P : A→Prop} {Q : B→Prop}
    (card : Nat.card {a // P a}=Nat.card {b // Q b}) : (∃a,P a) ↔ ∃b,Q b := by
  have pos {X : Type} [Finite X] : (0<Nat.card X) ↔ Nonempty X := by rw [Nat.card_pos_iff]; exact and_iff_left inferInstance
  calc (∃a,P a) ↔ Nonempty {a // P a} := nonempty_subtype.symm
       _ ↔ 0 < Nat.card {a // P a} := pos.symm
       _ ↔ 0 < Nat.card {b // Q b} := iff_of_eq (congrArg (0<·) card)
       _ ↔ Nonempty {b // Q b} := pos
       _ ↔ ∃b,Q b := nonempty_subtype

theorem converted_correct (S : GlobalParityNamedRequest.Source) :
    (convert S).n≤(CNFPad.raw (convert S)).length ∧ ((∃a:Fin (convert S).n→Bool,Holds (convert S).F a) ↔ ∃b,S.circ.eval b=true) := by
  let J:=GlobalParityNamedRequest.ready S.circ S.positive
  have card : Nat.card {a : Fin J.vars→Bool // Holds J.f a}=Nat.card {b // S.circ.eval b=true} := GlobalParityNamedRequest.counted S.circ S.positive
  exact ⟨GlobalParityNamedRequest.bound S.circ S.positive, @existence (Fin J.vars→Bool) (Fin S.n→Bool) inferInstance inferInstance (Holds J.f) (fun b=>S.circ.eval b=true) card⟩

attribute [local irreducible] convert circuit in
theorem original (p : WilliamsHierarchy.Program) : ∃V : ReductionLanguages.Verifier,
    Computes Instance.source (fun I=>CNFPad.raw (job V I)) ∧ ∀I : Instance,
    let J:=job V I
    J.n≤(CNFPad.raw J).length ∧ (expr J).degree≤3*J.m ∧
    ∀R : ℕ,J.n≤R → (total (expr J) [] R=0 ↔ Valid (CircuitLanguages.Fields.word I.x) (I.history p)) := by
  obtain ⟨V,_,_,_,_,build⟩:=WilliamsTableau.original p
  refine ⟨V,physical V,?_⟩
  intro I; let C:=circuit V I; let J:=job V I
  obtain ⟨bound, equiv_⟩ := converted_correct (named V I)
  refine ⟨bound, cnf_deg Fin.val J.F J.three, ?_⟩
  intro R fit
  have correct : (¬∃b,C.eval b=true) ↔ Valid (CircuitLanguages.Fields.word I.x) (I.history p) := by unfold C circuit;exact (build I).2.2
  exact (values J fit).trans ((not_congr equiv_).trans correct)
end Paper7.WilliamsIKW.SumCheck.Compact
#print axioms Paper7.WilliamsIKW.SumCheck.Compact.original
