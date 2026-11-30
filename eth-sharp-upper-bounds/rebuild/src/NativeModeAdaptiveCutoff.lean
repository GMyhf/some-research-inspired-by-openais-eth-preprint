import T2UniformResourceZeroSize
import T2UniformResourceHigh
import HighParityEntry
import T2PhysicalGate


set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
noncomputable section

namespace SharpETH.HighLaunch
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.ReductionLanguages
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation
open SharpETH.Compact

private def fallback (x : BareParityInput) : Query :=
  ⟨x.q.n,Finset.univ,x.scoped.launch.rows⟩

private theorem fallback_prepare :
    Computes BareParityInput.file (fun x=>(fallback x).static) := by
  let mark := fun x : BareParityInput=>tally x.q.n
  have header : Prints BareParityInput.file (fun x=>List.ofFn (flags (fallback x))) := by
    apply ((copy BareParityInput.file).first.then_ (substitute mark (fun _=>[true]))).congr
    intro x
    rw [←List.map_eq_flatMap]
    have ff : flags (fallback x) = fun _ : Fin x.q.n => true := by
      funext i
      simp [flags,fallback]
    rw [ff]
    rw [List.ofFn_const x.q.n true]
    simp only [List.map_const',mark,List.length_replicate,tally]
  let keep := (copy (fun x : BareParityInput=>x.scoped.launch.static)).second
  exact header.computes.both (parity_to_static.then_ keep.computes)

private theorem fallback_count (x : BareParityInput) :
    (fallback x).sourceCount = NativeSourceCount.sourceCount x.q := by
  change (Query.mk x.q.n Finset.univ (normalizedQuery x.q).rows).sourceCount = _
  rw [source_preserved,raw_count_eq_native]

private theorem fallback_rows (x : BareParityInput) : (fallback x).rows.length=x.q.rows.length := by
  simp [fallback,BareParityInput.scoped,Ingress.launch,normalizedQuery]

private theorem fallback_static_length (x : BareParityInput) :
    (fallback x).static.length=x.scoped.launch.static.length := by
  simp only [Query.static,exact_pair_length,List.length_ofFn]
  rfl

private theorem mode_to_zero_size (q : NativeIncidenceEnvelope.Query) (p : Nat)
    (z : q.n = 0) (normal : ∀ r∈q.rows,r=[∅]) :
    ∃ a : ZeroMode, a.src = pair (tally p) q.input ∧
      a.answer = lowBits (p+1) (NativeSourceCount.sourceCount q) ∧
      a.retained=p ∧ a.rows.length=q.rows.length := by
  rcases q with ⟨n,r⟩
  change n=0 at z
  subst n
  exact ⟨⟨p,r,normal⟩,rfl,rfl,rfl,rfl⟩

/-- Uniform small-input solver over the same raw-parity ABI, without a
dense callback. Full assignment traversal is polynomially charged here
because the declared width is bounded by the fixed cutoff. -/
theorem raw_parity_cutoff_poly_bound (N : Nat) :
    ∃ M : Decider, ∃ o : Fin M.k, ∃ H h V v : Nat, ∀ x : BareParityInput, x.q.n<N →
      ∃ t ≤ H*(x.file.length+1)^h,
        FileCall.Returns M o (Fields.word x.file)
          (Fields.word (lowBits (x.q.n+1) (NativeSourceCount.sourceCount x.q)))
          t (V*(x.file.length+1)^v) := by
  classical
  obtain ⟨D,d,I,f,read_⟩ := zero_residual_reader
  obtain ⟨M,o,B,b,A,a,C,c,E,e,run⟩ :=
    call_from_sender BareParityInput.file fallback fallback_prepare D d
  obtain ⟨J,j,stat⟩ := raw_parity_static_poly
  let p := max e (max (j*a) (max (j*b) (max (j*c) f)))
  let G := I*3^f
  let K := E + A*J^a + B*J^b + C*(3*J)^c + 3
  refine ⟨M,o,K+2^N*(B*J^b+28*G),p,K+16*G,p,?_⟩
  intro x hx
  let Q := fallback x
  let X := x.file.length+1
  let F := G*X^f
  let S := E*X^e
  let R := A*(Q.static.length+1)^a
  let P := B*(Q.static.length+1)^b
  let L := C*(Q.static.length+Q.n+Width Q+1)^c
  have each (i : Fin (2^Width Q)) :
      ∃ t≤F, FileCall.Returns D d
        (Fields.word (pair (tally Q.n) (Q.modeQuery (branchAt Q i)).input))
        (Fields.word (lowBits (Q.n+1)
          (NativeSourceCount.sourceCount (Q.modeQuery (branchAt Q i))))) t F := by
    have z := all_high_zero_width Q (branchAt Q i) rfl
    have norm := all_high_nonempty_singleton Q (branchAt Q i) rfl
    obtain ⟨mode,in_,out_,vars,rows⟩ := mode_to_zero_size (Q.modeQuery (branchAt Q i)) Q.n z norm
    have fits : mode.rows.length≤x.q.rows.length := by
      rw [rows,←fallback_rows x]
      change ((Q.rows.map (Q.row (branchAt Q i))).filter (fun row=> !row.isEmpty)).length≤Q.rows.length
      simpa only [List.length_map] using (List.filter_sublist
        (p:=fun row=>!row.isEmpty) (l:=Q.rows.map (Q.row (branchAt Q i)))).length_le
    have cap : I*(mode.src.length+1)^f ≤ F := by
      calc
        _ ≤ I*(3*X)^f := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (zero_rest_linear x mode vars fits) _)
        _ = F := by unfold F G; rw [mul_pow,mul_assoc]
    obtain ⟨t,ht,ret⟩ := read_ mode
    have rereturn := space_mono ret cap
    rw [in_,out_] at rereturn
    exact ⟨t,ht.trans cap,rereturn⟩
  obtain ⟨t,ht,ret⟩ := run x F F each
  have x1 : 1 ≤ X := by dsimp [X]; omega
  have nx : Q.n ≤ Q.static.length := by
    simp [Q,Query.static,exact_pair_length]
    omega
  have wx : Width Q ≤ Q.n := Paper7.NativePhysicalSlots.count (flags Q)
  have pBound (coeff base d : Nat) (h : base ≤ coeff * X^j) (hd : j*d ≤ p) :
      base^d ≤ coeff^d*X^p := by
    calc
      _ ≤ (coeff*X^j)^d := Nat.pow_le_pow_left h d
      _ = coeff^d*X^(j*d) := by rw [mul_pow,pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right x1 hd)
  have static : Q.static.length+1 ≤ J*X^j := by
    change (fallback x).static.length+1 ≤ _
    rw [fallback_static_length]
    exact stat x
  have long : Q.static.length+Q.n+Width Q+1 ≤ (3*J)*X^j := by
    calc
      _ ≤ 3*(Q.static.length+1) := by omega
      _ ≤ 3*(J*X^j) := Nat.mul_le_mul_left _ static
      _ = _ := by ring
  have sB : S ≤ E*X^p := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right x1 (by dsimp [p]; omega))
  have rB : R ≤ (A*J^a)*X^p := by
    simpa only [mul_assoc] using Nat.mul_le_mul_left A (pBound J _ a static (by dsimp [p]; omega))
  have pB : P ≤ (B*J^b)*X^p := by
    simpa only [mul_assoc] using Nat.mul_le_mul_left B (pBound J _ b static (by dsimp [p]; omega))
  have lB : L ≤ (C*(3*J)^c)*X^p := by
    simpa only [mul_assoc] using Nat.mul_le_mul_left C (pBound (3*J) _ c long (by dsimp [p]; omega))
  have fB : F ≤ G*X^p := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right x1 (by dsimp [p]; omega))
  have hN : Q.H.card ≤ N := by
    have h : Q.H.card≤x.q.n := by simp [Q,fallback]
    omega
  have high : 2^Q.H.card≤2^N := Nat.pow_le_pow_right (by decide) hN
  have one : 3≤3*X^p := Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0<X by omega))
  have base : S+R+P+L+3 ≤ K*X^p := by
    calc
      _ ≤ E*X^p + A*J^a*X^p + B*J^b*X^p + C*(3*J)^c*X^p + 3*X^p := by omega
      _ = _ := by unfold K; ring
  have core : 2^Q.H.card*(P+28*F) ≤ 2^N*((B*J^b+28*G)*X^p) := by
    apply Nat.mul_le_mul high
    calc
      _ ≤ (B*J^b)*X^p+28*(G*X^p) := Nat.add_le_add pB (Nat.mul_le_mul_left _ fB)
      _ = _ := by ring
  change t ≤ S+R+P+2^Q.H.card*(P+28*F)+L+3 at ht
  change FileCall.Returns M o _ _ t (max S (max R (max (P+16*F) L))) at ret
  rw [fallback_count] at ret
  refine ⟨t,?_,?_⟩
  · calc
      _ ≤ (S+R+P+L+3)+2^Q.H.card*(P+28*F) := by omega
      _ ≤ K*X^p+2^N*((B*J^b+28*G)*X^p) := Nat.add_le_add base core
      _ = _ := by ring
  · refine space_mono ret ?_
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    all_goals
      change _ ≤ (K+16*G)*X^p
      rw [Nat.add_mul,Nat.mul_assoc]
      omega

#print axioms raw_parity_cutoff_poly_bound
end SharpETH.HighLaunch



set_option autoImplicit false
set_option warningAsError true

namespace SharpETH.HighLaunch
open Paper7 NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

/-- The physical raw count width comparison, read from the original
tally, neither supplied by the caller nor guessed from the row payload. -/
theorem raw_parity_print_lt (N : Nat) :
    Prints BareParityInput.file (fun x => decide (x.q.n<N)::x.file) := by
  let src := BareParityInput.file
  let n := fun x : BareParityInput => x.q.n
  let low := fun x : BareParityInput => [decide (x.q.n<N)]
  have read : Prints src (fun x=>tally (n x)) := (copy src).first
  have cmp : Prints src low := by
    apply ((read.both (constant src (tally N))).then_ (lessThan (fun i=>tally (n i)) (fun _=>tally N))).congr
    intro i
    simp [low,tally,n]
  exact cmp.append (copy src)

/-- The same raw-parity program dispatches before either count call, then
returns the physically selected branch's answer, with additive time and
a peak (rather than elapsed-time-controlled) visited-tape space bound. -/
theorem raw_parity_dispatch_lt (N : Nat) (small large : Routine) :
    ∃ Z : Routine, ∃ A a B b : Nat, ∀ (x : BareParityInput) (y : Word) (t W : Nat),
      (if x.q.n < N then small else large).takes x.file y t W →
      let P := A*(x.file.length+1)^a
      let Q := B*(x.file.length+1)^b
      ∃ u ≤ P+1+Q+t, Z.takes x.file y u (max P (Q+W)) := by
  obtain ⟨R,B,b,select⟩ := marked large small
  obtain ⟨D,d,A,a,prepare⟩ := forward (raw_parity_print_lt N) R.device R.out
  refine ⟨⟨D,d⟩,A,a,B,b,?_⟩
  intro x y t W h
  dsimp only
  have q : (if decide (x.q.n<N) then small else large).takes x.file y t W := by
    by_cases hr : x.q.n<N <;> simpa [hr] using h
  obtain ⟨r,hr,run⟩ := select _ _ _ _ _ q
  obtain ⟨u,hu,last⟩ := prepare x (Fields.word y) r _ run
  exact ⟨u,by omega,last⟩

#print axioms raw_parity_print_lt
#print axioms raw_parity_dispatch_lt
end SharpETH.HighLaunch

