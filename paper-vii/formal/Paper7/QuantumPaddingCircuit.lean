import Paper7.QuantumCircuitOutputs
import Paper7.QuantumHardSpace

/-! On a fresh pair initialized to 00, the original CZ acts identically
on the first-qubit state. The full padded gate list, including its
qubit indices, thus retains the original HTH irrational marginal. -/
noncomputable section
namespace Paper7.QuantumPadding
open QuantumGates QuantumSegments QuantumFrontier QuantumCircuit QuantumMarginal
open scoped Classical BigOperators
def ground (n:ℕ):Basis n:=fun _=>false
def quiet (i:Fin n) (y:Basis n):Prop:=∀j,j≠i→y j=false
def lift (i:Fin n) (a:Bool→ℂ) (y:Basis n):ℂ:=if quiet i y then a (y i) else 0
def zeroVector (b:Bool):ℂ:=if b=false then 1 else 0
def small (g:Single) (v:Bool→ℂ) (y:Bool):ℂ:=oneGate g y false*v false+oneGate g y true*v true
theorem input_ (i:Fin n):input (ground n)=lift i zeroVector:=by
  funext y;by_cases q:quiet i y
  · rw [lift,if_pos q];unfold input zeroVector
    have iff_:y=ground n ↔ y i=false:=⟨fun h=>congrFun h i,fun h=>by
      funext j;by_cases e:j=i;· simpa [e,ground] using h
      · exact q j e⟩
    simp [iff_]
  · have ne:y≠ground n:=fun h=>q (by subst y;intro _ _;rfl)
    simp [input,lift,ne,q]
theorem quiet_update (i:Fin n) (y:Basis n) (b:Bool):quiet i (Function.update y i b) ↔ quiet i y:=by
  unfold quiet;constructor <;>intro h j ne <;>simpa [Function.update_of_ne ne] using h j ne
theorem lifted (i:Fin n) (g:Single) (a:Bool→ℂ):exactGate (.single i g) (lift i a)=lift i (small g a):=by
  funext y;change oneStep i (oneGate g) (lift i a) y=_
  by_cases q:quiet i y <;>simp [oneStep,lift,quiet_update,q,small]
def firstGates (i:Fin n):List (Gate n):=[.single i .H,.single i .T,.single i .H]
def psi:Bool→ℂ:=small .H (small .T (small .H zeroVector))
theorem at_first (i:Fin n):applyAll exactGate (firstGates i) (input (ground n))=lift i psi:=by
  rw [input_ i];simp [firstGates,applyAll,lifted,psi]
theorem at_zero:psi false=standard QuantumHTH.gates false false:=by
  simp [psi,small,zeroVector,standard,QuantumHTH.gates,complexComp];ring
theorem patch_self (y:Basis n) (i j:Fin n):patch y i j (side y i j)=y:=by
  funext z;by_cases h:z=i <;>by_cases k:z=j <;>simp [patch,set2,side,Function.update_apply,h,k] <;>rintro rfl <;>rfl
theorem diagonal (i j:Fin n) (v:State n) (y:Basis n):
    twoStep i j (twoGate .CZ) v y=(if y i&&y j then -1 else 1)*v y:=by
  let p:=side y i j
  have entry (a:Pair):twoGate .CZ (side y i j) a=if a=p then (if y i&&y j then -1 else 1) else 0:=by
    rcases a with ⟨b,c⟩;cases e:y i <;>cases f:y j <;>cases b <;>cases c <;>simp [twoGate,side,p,e,f]
  simp only [twoStep,entry,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,p,patch_self]
theorem fresh (i j k:Fin n) (ij:i≠j) (ki:k≠i) (v:Bool→ℂ):exactGate (.double i j ij .CZ) (lift k v)=lift k v:=by
  funext y;change twoStep i j _ _ y=_
  rw [diagonal];by_cases q:quiet k y
  · simp [q i ki.symm]
  · simp [lift,q]
def ancillaL (j:ℕ) (i:Fin j):Fin (2*j+1):=⟨2*i.val+1,by omega⟩
def ancillaR (j:ℕ) (i:Fin j):Fin (2*j+1):=⟨2*i.val+2,by omega⟩
theorem apart (j:ℕ) (i:Fin j):ancillaL j i≠ancillaR j i:=by intro h;have e:=congrArg Fin.val h;change 2*i.val+1=2*i.val+2 at e;omega
theorem off (j:ℕ) (i:Fin j):(0:Fin (2*j+1))≠ancillaL j i:=by intro h;have e:=congrArg Fin.val h;change 0=2*i.val+1 at e;omega
def extra (j:ℕ):List (Gate (2*j+1)):=List.ofFn (fun i:Fin j=>.double (ancillaL j i) (ancillaR j i) (apart j i) .CZ)
def gates (j:ℕ):=firstGates (0:Fin (2*j+1))++extra j
theorem preserved (gs:List (Gate n)) (v:State n) (h:∀g∈gs,exactGate g v=v):applyAll exactGate gs v=v:=by
  induction gs with | nil=>rfl | cons g gs ih=>rw [applyAll,LinearMap.comp_apply,h g (by simp)];exact ih (fun a ha=>h a (by simp [ha]))
theorem appended (gs hs:List (Gate n)) (v:State n):applyAll exactGate (gs++hs) v=applyAll exactGate hs (applyAll exactGate gs v):=by
  induction gs generalizing v with | nil=>rfl | cons g gs ih=>exact ih (exactGate g v)
theorem final_ (j:ℕ):applyAll exactGate (gates j) (input (ground _))=lift 0 psi:=by
  rw [gates,appended,at_first];apply preserved;intro g hg
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hg
  exact fresh _ _ _ (apart j i) (off j i) psi
theorem counts (j:ℕ):doubles (gates j)=j ∧ denom (gates j)=2:=by
  have g (i:Fin j):count2 (.double (ancillaL j i) (ancillaR j i) (apart j i) .CZ)=1:=rfl
  have z (i:Fin j):number (.double (ancillaL j i) (ancillaR j i) (apart j i) .CZ)=0:=rfl
  simp [gates,extra,firstGates,doubles,denom,List.map_ofFn,count2,number,k1,k2,Function.comp_def]
theorem original (j:ℕ):marginal (gates j) (ground _) (ground _) {0}=(2+Real.sqrt 2)/4:=by
  have each (y:Basis (2*j+1)):(if allowed {0} (ground _) y then prob (gates j) (ground _) y else 0)=
      if y=ground _ then Complex.normSq (standard QuantumHTH.gates false false) else 0:=by
    by_cases e:y=ground _
    · subst y;simp [allowed,prob,amplitude,final_,lift,quiet,ground,at_zero]
    · by_cases q:quiet 0 y
      · have b:y 0≠false:=by
          intro bit;apply e;funext z;by_cases zz:z=0
          · simpa [zz,ground] using bit
          · exact q z zz
        simp [allowed,ground,b,e]
      · simp [prob,amplitude,final_,lift,q,e]
  rw [marginal];simp_rw [each];simp [QuantumHTH.probability]
#print axioms original
#print axioms counts
end Paper7.QuantumPadding
end
