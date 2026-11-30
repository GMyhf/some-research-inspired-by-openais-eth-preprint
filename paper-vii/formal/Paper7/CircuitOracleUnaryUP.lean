import Paper7.CircuitOracleUnaryUPFile
import Paper7.CircuitOracleRelativeCounts
import Paper7.CircuitLanguageExplicitCounts

namespace Paper7.CircuitLanguages.Relativized
open ReductionLanguages

def Complexity.UP (A : Word→Bool) (L : Language):Prop:=
  ∃V : Complexity.Verifier A,∃c d : ℕ,∀x,
    (L x↔∃y : Fin (c*(x.1+1)^d)→Bool,Complexity.Accept A V.device (pair x y)) ∧
    ∀y z : Fin (c*(x.1+1)^d)→Bool,Complexity.Accept A V.device (pair x y)→Complexity.Accept A V.device (pair x z)→y=z

namespace UnaryUP
open Preparation Probes
open scoped Classical

def cut (e : ℕ) (x : Input) (y : Fin (width e x.1)→Bool):Fin (x.1^e)→Bool:=
  fun i=>y (Fin.castLE (Nat.pow_le_pow_left (Nat.le_succ _) _) i)

theorem verifier (a : Exponent) (e : ℕ):∃V : Complexity.Verifier (UnaryStage.oracle a),∀(x : Input) (y : Fin (width e x.1)→Bool),
    Complexity.Accept (UnaryStage.oracle a) V.device (pair x y)↔clean (x.1^e) y ∧ UnaryStage.output a e x (cut e x y)=true:=by
  let A:=UnaryStage.oracle a
  obtain ⟨p,d,size⟩:=bounded e
  obtain ⟨V,execute⟩:=FileAsk.guarded (program e) (selection e) p d size A
  refine ⟨V,?_⟩;intro x y
  rw [execute]
  change A (query e (pair x y))=true ↔ _
  rw [paired]
  by_cases ok:clean (x.1^e) y
  · rw [if_pos ok];simp only [ok,true_and]
    rw [(UnaryStage.checked a e x (cut e x y)).2]
    exact Iff.of_eq (congrArg (fun b : Bool=>b=true) (Scheme.raw_bit (CircuitScheme.scheme a.ticks) (UnaryStage.completed a)
      (Fields.natField e++Fields.bits x) (List.ofFn (cut e x y))))
  · rw [if_neg ok];simp only [ok,false_and]
    have zero:A []=false:=(CircuitScheme.scheme a.ticks).equation (UnaryStage.completed a) []
    rw [zero];decide

theorem unambiguous (a : Exponent) (e : ℕ):Complexity.UP (UnaryStage.oracle a) (UnaryStage.language a e):=by
  obtain ⟨V,checked⟩:=verifier a e
  refine ⟨V,1,e,?_⟩;intro x
  rw [show 1*(x.1+1)^e=width e x.1 from Nat.one_mul _]
  have fit:x.1^e≤width e x.1:=Nat.pow_le_pow_left (Nat.le_succ _) _
  constructor
  · rw [UnaryStage.language_iff]
    constructor
    · rintro ⟨v,yes⟩
      refine ⟨ExplicitFile.padded v,(checked x _).mpr ⟨fun i hi=>dif_neg (by omega),?_⟩⟩
      change UnaryStage.output a e x (fun i=>ExplicitFile.padded v (Fin.castLE fit i))=true
      rw [ExplicitFile.exact_prefix];exact yes
    · rintro ⟨v,yes⟩;exact ⟨cut e x v,((checked x v).mp yes).2⟩
  · intro y z yh zh
    obtain ⟨cy,hy⟩:=(checked x y).mp yh
    obtain ⟨cz,hz⟩:=(checked x z).mp zh
    have agree:=List.ofFn_inj.mp (UnaryStage.unambiguous a e x _ _ hy hz)
    funext j
    by_cases low:j.val<x.1^e
    · exact congrFun agree ⟨j.val,low⟩
    · exact (cy j (by omega)).trans (cz j (by omega)).symm

theorem separation (a : Exponent) (k : ℕ):Complexity.UP (UnaryStage.oracle a) (UnaryStage.language a (k+1)) ∧
    ∀{q h : ℕ} (M : Machine q h) (T : ℕ→ℕ) (C : ℝ),
      (∀ᶠn in Filter.atTop,(T n:ℝ)≤C*(2:ℝ)^(((n:ℝ)^(((k+1:ℕ):ℝ)*a.alpha))/32))→
        ¬DecidesWithin M (UnaryStage.oracle a) (UnaryStage.language a (k+1)) T:=
  ⟨unambiguous a _,fun M T C h=>UnaryStage.all_powers a k M T C h⟩

end UnaryUP
end Paper7.CircuitLanguages.Relativized
#print axioms Paper7.CircuitLanguages.Relativized.UnaryUP.separation




