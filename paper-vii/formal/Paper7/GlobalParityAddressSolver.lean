import Paper7.GlobalParityExactRandomReduction
import Paper7.CircuitLanguageDecisionOutput

/-! Substitute any ordinary polynomial decider for the language of the
specified physical address. Its finite control actually runs on the four
printed question words and the resulting bits are combined on ordinary files. -/
noncomputable section
namespace Paper7.GlobalParityAddressSolver
open GlobalParityBareModulusData GlobalParityModulusMenu GlobalParityExactRandomReduction
open NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionFixedPhysicalMap
open WordSimulation.MultiTape DefinitionalCNF GlobalParityReflectedQuery PermissionExposedDoubleWire
open scoped Classical

def PolynomialDecision (L:Language) : Prop := ∃D:Decider,∃C d:ℕ,ReductionLanguages.DecidesWithin D L (fun n=>C*(n+1)^d)

/-- Domain condition independent of the source SAT verifier: the target
language agrees on every correctly spelt reflected request with the true
lowest bit of that geometry's zero-mode native return. -/
def AddressLanguage (L:Language) : Prop :=
  ∀(k:ℕ) (F:CNF (Fin k)) (sm:∀v,Fintype.card (CNFCloning.Fiber F v)≤3) (th:∀c∈F,c.length≤3),
    L (Fields.word (wire (request F sm th))) ↔
      (GlobalParityNativeAddress.word (G F) (geo F sm th) (fun _=>false) 0
        (PermissionExposedRun.precision (G F) 0 0 0-1)).val%2=1

theorem bit_value {q:Input} {z:ZMod 2} {L:Language} (addr:AddressLanguage L)
    (ans:GlobalParityWholeRequest.Answers q z.val) : L q ↔ z≠0 := by
  obtain ⟨k,F,sm,th,record,low⟩:=ans
  have eq:q=Fields.word (wire (request F sm th)) := (Fields.word_bits q).symm.trans (congrArg Fields.word record)
  rw [eq,addr k F sm th,low (fun _=>false) 0 0 0 0,Nat.mod_eq_of_lt (ZMod.val_lt z)]
  constructor
  · intro h hz;subst z;norm_num at h
  · intro h;have nz : z.val≠0:=fun zero=>h ((ZMod.val_eq_zero z).mp zero)
    have small : z.val<2:=ZMod.val_lt z
    omega

theorem decision_file {L:Language} (fast:PolynomialDecision L) (q:T→Input) :
    Exec (fun t=>Fields.bits (q t)) (fun t=>[decide (L (q t))]) := by
  obtain ⟨D,C,d,solves⟩:=fast
  refine ⟨DecisionOutput.device D,DecisionOutput.destination D,C+3,d,?_⟩;intro t
  obtain ⟨u,small,halt,ans⟩:=solves (q t)
  have val_:(run D.machine (D.initial (q t)) u).register D.accept=decide (L (q t)) :=
    Bool.eq_iff_iff.mpr (ans.trans (by simp))
  have h:=DecisionOutput.printed D (q t) u halt
  change Decoder.At _ _ (Fields.word (Fields.bits (q t))) _ _
  simp only [Fields.word_bits,val_] at h ⊢
  apply widen h
  have pos:0<((q t).1+1)^d:=pow_pos (Nat.succ_pos _) _
  change u≤C*((q t).1+1)^d at small
  rw [Nat.add_mul];omega

def flag (b:Bool) : List Bool := if b then [true] else []

theorem flagged {s:T→List Bool} {b:T→Bool} (p:Exec s (fun t=>[b t])) : Exec s (fun t=>flag (b t)) := by
  exact PermissionFixedPhysicalMap.compose p (printed ((substitute (fun t=>[b t]) flag).congr (fun _=>by simp)))

theorem four (p:Fin 4→Prop) : p 0 ∧ p 1 ∧ p 2 ∧ p 3 ↔ ∀i,p i :=
  ⟨fun h i=>by fin_cases i <;>first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2,
   fun h=>⟨h 0,h 1,h 2,h 3⟩⟩

theorem flagTruth (g:Bool) (p:Prop) [Decidable p] :
    (if g=false then [false] else if p then [false] else [true])=[decide (g=true ∧ ¬p)] := by
  cases g <;>by_cases h:p <;>simp [h]

theorem run_ {L:Language} (addr:AddressLanguage L) (fast:PolynomialDecision L) (V:Verifier) (c e:ℕ) :
    Exec (@bare c e) (fun t=>[decide (positive V t)]) := by
  obtain ⟨q,computed,returns⟩:=GlobalParityBareModulusRequests.requested V c e
  let yes:=fun (t:Tape c e) (i:Fin 4)=>decide (answer V t i≠0)
  have one (i:Fin 4) : Exec bare (fun t=>flag (yes t i)) := by
    apply flagged
    have pre : Exec bare (fun t=>Fields.bits (q i t)) := by simpa only [Exec,Fields.word_bits] using computed i
    have second:=decision_file fast (q i)
    have eq : (fun t=>[decide (L (q i t))])=(fun t=>[yes t i]) := by
      funext t;apply congrArg (fun b:Bool=>[b]);apply Bool.eq_iff_iff.mpr
      simp only [yes,decide_eq_true_eq];exact bit_value addr (returns i t)
    rw [eq] at second
    exact PermissionFixedPhysicalMap.compose pre second
  have all_:=append (one 0) (append (one 1) (append (one 2) (one 3)))
  have or_:=branch all_ (printed (constant (@bare c e) [false])) (printed (constant (@bare c e) [true]))
  have verdict:=branch (printed (selected_file c e)) (printed (constant (@bare c e) [false])) or_
  obtain ⟨D,o,C,d,exec⟩:=verdict; refine ⟨D,o,C,d,?_⟩;intro t
  have enabled:(modulusWord t).length=0 ↔ gate t=false := by
    unfold modulusWord GlobalParityBareModulusData.gate;cases GlobalParitySelectedFour.pick (words t) <;>
      simp [NormalBarrier.BinaryModulus.RawTape.bits_length]
  have absent : (flag (yes t 0)++(flag (yes t 1)++(flag (yes t 2)++flag (yes t 3)))).length=0 ↔
      ∀i,answer V t i=0 := by
    have eq (i:Fin 4) : (flag (yes t i)).length=0 ↔ answer V t i=0 := by
      by_cases h:answer V t i=0 <;>simp [flag,yes,h]
    simp only [List.length_append,Nat.add_eq_zero_iff,eq]
    exact four (fun i=>answer V t i=0)
  have eq:(if (modulusWord t).length=0 then [false] else if
    (flag (yes t 0)++(flag (yes t 1)++(flag (yes t 2)++flag (yes t 3)))).length=0 then [false] else [true])=
    [decide (positive V t)] := by
    simp only [enabled,absent,positive]
    apply (flagTruth (gate t) (∀i,answer V t i=0)).trans
    apply congrArg (fun b:Bool=>[b]);apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq]
  change Decoder.At D o (Fields.word (bare t)) (Fields.word [decide (positive V t)]) _
  rw [←eq];exact exec t

#print axioms run_
end Paper7.GlobalParityAddressSolver
end
