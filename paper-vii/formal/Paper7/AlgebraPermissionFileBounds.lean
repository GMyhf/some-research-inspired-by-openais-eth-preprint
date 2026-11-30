import Paper7.AlgebraPermissionIndexedFile

/-! Size of the true physical occurrence-cloned ordinary formula for
any positive replication count, including one and the exact published
ceiling of the squared real logarithm. -/
namespace Paper7.PermissionFileBounds
open Finset HCSwitch CopyCuts PhysicalCells HamiltonianPorts DefinitionalCNF OrdinaryPermissions HCPermissions
  OccurrenceCycle FixedClause
open scoped Classical
noncomputable section
variable {N K:ℕ}(root:Fin N)(s:HCPermissions.P (K:=K) (loopless N)→Bool)
def logSize (N:ℕ):ℕ:=Nat.clog 2 (N+2)+1
abbrev Name (root:Fin N)(K:ℕ):=Copy (template (K:=K) (loopless N) root)

theorem clauseCount {V:Type}(F:CNF V)(m:model F):F.length≤lengthSum F:=by
  obtain ⟨a,ok⟩:=m
  induction F with
  | nil=>rfl
  | cons c F ih=>
    have nonempty:c≠[]:=by rintro rfl;have h:=ok [] (List.mem_cons_self ..);simp [clauseValue] at h
    have pos:=List.length_pos_iff.mpr nonempty
    have rest:=ih (fun z hz=>ok z (List.mem_cons_of_mem _ hz))
    change F.length+1≤c.length+lengthSum F;omega

theorem shape (large:2≤N)(pos:0<K):Fintype.card (Name root K)+(PhysicalCells.F root s).length≤2*lengthSum (PhysicalCells.F root s):=by
  cases N with
  | zero=>exact root.elim0
  | succ z=>
    let G:=loopless (z+1);let A:=template (K:=K) G root
    let rep (_:Edge (z+1)):Fin K:=⟨0,pos⟩
    let p:=TourSampling.sampled (1:TourSampling.Order z)
    let data:=bits (fun _=>true) (fun e i=>if i=rep e then TourSampling.available p e else true)
    have one:Fintype.card (model (immutable G root data))=1:=TourSampling.has_one root large rep p
    have m:Nonempty (model (immutable G root data)):=Fintype.card_pos_iff.mp (by omega)
    have same:=HCPermissions.invariant G root s data
    have clauses:(PhysicalCells.F root s).length≤lengthSum (PhysicalCells.F root s):=by
      have eq:=congrArg List.length same;simp only [incidences,List.length_map] at eq
      change (PhysicalCells.F root s).length=(immutable G root data).length at eq
      rw [eq,size_same same];exact clauseCount _ m.some
    have names:Fintype.card (Name root K)≤lengthSum (PhysicalCells.F root s):=by
      have base:Fintype.card (Name root K)=lengthSum A:=copy_count A
      have painted:lengthSum (sourceAt A (atPos A s))=lengthSum A:=by
        simp only [lengthSum,sourceAt,List.map_ofFn,Function.comp_def,List.length_ofFn]
        exact congrArg List.sum (List.ofFn_getElem_eq_map A List.length)
      rw [base,←painted];change lengthSum _≤lengthSum (sourceAt A (atPos A s)++implications A);simp [lengthSum]
    omega

theorem copies (N:ℕ):printedK N≤logSize N^2:=by
  let x:=Real.logb 2 (N+2:ℕ)
  have zero:0≤x:=Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1≤N+2 by omega))
  have ceil:⌈x⌉₊=Nat.clog 2 (N+2):=Real.natCeil_logb_natCast 2 (N+2)
  have bound:x≤(logSize N:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast (show ⌈x⌉₊≤logSize N by rw [ceil];unfold logSize;omega))
  apply Nat.ceil_le.mpr;rw [Nat.cast_pow];exact (sq_le_sq₀ zero (Nat.cast_nonneg _)).mpr bound

theorem budget (large:2≤N)(pos:0<K)(t:ℕ)(l:1≤t)(limit:K≤logSize N^t):
    Fintype.card (Name root K)+(PhysicalCells.F root s).length+lengthSum (PhysicalCells.F root s)
      ≤30000*(N+2)^2*logSize N^t:=by
  let X:=(N+2)^2;let L:=logSize N
  have lp:0<L:=by unfold L logSize;omega
  have step:Nat.clog 2 N+1≤L:=Nat.add_le_add_right (Nat.clog_mono_right _ (by omega)) _
  have power:L≤L^t:=by simpa only [pow_one] using Nat.pow_le_pow_right lp l
  have xstep:(N+1)^2≤X:=Nat.pow_le_pow_left (by omega) 2
  have base:=PhysicalCells.base_cost root
  have base':lengthSum (formula (loopless N) root)≤3000*X*L^t:=base.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ xstep) (step.trans power))
  have edges:N*(N-1)≤X:=by change _≤(N+2)^2;rw [pow_two];exact Nat.mul_le_mul (by omega) (by omega)
  have mult:1≤L^t:=Nat.one_le_pow _ _ lp
  have mass: N*(N-1)≤X*L^t:=edges.trans (Nat.le_mul_of_pos_right _ mult)
  have pins:N*(N-1)*K≤X*L^t:=Nat.mul_le_mul edges limit
  have physical:=PhysicalCells.physical_size root s
  rw [PhysicalCells.pin_dimension,PhysicalCells.edge_dimension] at physical
  have total:=shape root s large pos
  change _≤30000*X*L^t;nlinarith only [base',mass,pins,physical,total]

#print axioms shape
#print axioms copies
#print axioms budget
end
end Paper7.PermissionFileBounds
