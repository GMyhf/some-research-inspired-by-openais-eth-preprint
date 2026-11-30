import Paper7.AlgebraPermissionExposedPackingRun
import Paper7.RawFamilyRAMFile

/-! One ordinary machine receives two actual endpoint bit blocks per
occurrence. It computes every selected column and load bit and returns
them as ordinary positions of its single standard binary result. -/
namespace Paper7.PermissionExposedPackingFile
open PermissionExposedFirstFit PermissionExposedPackingBits PermissionExposedPackingReads PermissionExposedPackingRun
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CircuitLanguages ReductionLanguages
variable {q:ℕ} [NeZero q]

def bit (es:ℕ→Pair q) (k:ℕ):Bool:=
  let word:=k/q;let a:=decide (word%2=1)
  decide (k%q=(owner (es (word/2)) a).val)
def payload (n:ℕ) (es:ℕ→Pair q):List Bool:=List.ofFn (fun k:Fin (2*n*q)=>bit es k.val)
def source (n R:ℕ) (es:ℕ→Pair q):Input:=RawFamily.binarySource (by decide:3≤252) ![n,q,R] (payload n es)

omit [NeZero q] in
theorem data_bit (es:ℕ→Pair q) (i:ℕ) (a:Bool) (r:Fin q):bit es (data 0 q i a.toNat r.val)=decide (r=owner (es i) a):=by
  have lim:a.toNat<2:=by cases a <;> decide
  have z:=Cuboid.radix (2*i+a.toNat) r.val q r.isLt
  have y:=Cuboid.radix i a.toNat 2 lim
  rw [Nat.mul_comm i 2] at y
  simp only [bit,data,Nat.zero_add,z.1,z.2,y.1,y.2]
  cases a <;> simp [Fin.ext_iff]
omit [NeZero q] in
theorem source_at (n:ℕ) (es:ℕ→Pair q) (i:ℕ) (hi:i<n):Source 0 i es (NativeBinary.memory (payload n es)):=by
  intro r a
  have lim:a.toNat<2:=by cases a <;> decide
  have cap:2*i+a.toNat<2*n:=by omega
  have low:data 0 q i a.toNat r.val<2*n*q:=by
    change 0+(2*i+a.toNat)*q+r.val<2*n*q
    simpa only [Nat.zero_add] using PermissionExposedPackingBits.offset_lt _ _ _ _ cap r.isLt
  have get:=NativeBinary.memory_at (payload n es) ⟨_,low.trans_eq List.length_ofFn.symm⟩
  exact get.trans (by simpa only [payload,List.get_eq_getElem,List.getElem_ofFn] using data_bit es i a r)
omit [NeZero q] in
theorem file_length (n R:ℕ) (es:ℕ→Pair q):(source n R es).1=(n+q+R+2*n*q+1)*8:=by
  simp [source,RawFamily.binarySource,FlattenedInput.encode,RawFamily.file,RawFamily.header,payload]
  ring

theorem ordinary:∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃A d:ℕ,
    Preparation.PrintsWithin D out f (fun t=>A*(t+1)^d) ∧
    ∀(n q:ℕ) [NeZero q] (R B:ℕ) (es:ℕ→Pair q),2≤R→B+B<(R-1)*q→(∀r,mass es n r≤B)→
      ∀i<n,∀h<q+2,∀c:Fin q,∀t<R,
        RawFamily.ram (source n R es) (f (source n R es)) (place (2*n*q) q R i h c t)=values R es i h c.val t:=by
  obtain ⟨D,out,f,A,d,printed,exec⟩:=RawFamily.all_files family (by decide)
  refine ⟨D,out,f,A,d,printed,?_⟩
  intro n q _ R B es reserve room bounded i hi h hh c t ht
  let v:Fin 3→ℕ:=![n,q,R]
  let xs:=payload n es
  have vals:=computed (q:=q) v n R ⟨rfl,rfl,rfl⟩ es (NativeBinary.memory xs) reserve (source_at n es) (by
    intro j hj;refine ⟨color R es j,fits_color R B es j room ?_⟩
    exact fun r=>((monotone_mass es r) hj.le).trans (bounded r))
  exact (exec v xs _).trans (vals.1 i hi h hh c t ht)

#print axioms ordinary
#print axioms file_length
end Paper7.PermissionExposedPackingFile
