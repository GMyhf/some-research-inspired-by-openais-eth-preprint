import Paper7.NativeBarrierCompactQuery

noncomputable section
namespace Paper7.NativeBarrierCompact.Parameters
open NativeBarrierFamily NativeBarrierGeometry NativeDfsControl.Files
open NativeBarrierFamily.Source
open NativePublicNumbers (power_from quotient_from logarithm_from add sub mul scale)

theorem label_power (x:Index):64^arity x=2^(6*exponent x.h):=by
  change ((2:ℕ)^6)^(x.k+1)=_
  rw [←pow_mul,x.k_value]

theorem labels_file:Prints source (fun i=>tally (64^arity i.1)):=by
  have fits (i:Input_):2^(6*exponent i.1.h)≤ i.1.h^2:=
    (Nat.pow_le_pow_right (by decide) (by omega:6*exponent i.1.h≤13*exponent i.1.h)).trans (block_fits i)
  have printed:=power_from source (fun i=>6*exponent i.1.h) (fun i=>i.1.h^2) fits
    (scale source 6 (fun i=>exponent i.1.h) exponent_file) square_file
  exact printed.congr (fun i=>congrArg tally (label_power i.1).symm)

theorem slots_file:Prints source (fun i=>tally (2^arity i.1)):=by
  apply packet_file.congr
  intro i
  apply congrArg tally
  change 2^exponent i.1.h=2^(i.1.k+1)
  rw [i.1.k_value]

theorem repunit_file:Prints source (fun i=>tally (NativeBarrierCode.repunit (arity i.1))):=
  quotient_from source (fun i=>64^arity i.1-1) (fun _=>63)
    (fun _=>show 0<(63:ℕ) from by decide)
    (sub source (fun i=>64^arity i.1) (fun _=>1) labels_file (constant source (tally 1)))
    (constant source (tally 63))

theorem first_base_file:Prints source
    (fun i=>tally (NativeBarrierCode.repunit (arity i.1)+64^arity i.1*NativeBarrierCode.repunit (arity i.1))):=
  add source (fun i=>NativeBarrierCode.repunit (arity i.1))
    (fun i=>64^arity i.1*NativeBarrierCode.repunit (arity i.1)) repunit_file
    (mul source (fun i=>64^arity i.1) (fun i=>NativeBarrierCode.repunit (arity i.1)) labels_file repunit_file)

theorem start_file:Prints source (fun i=>tally (NativeBarrierCode.base (arity i.1) (copies i.1.h))):=
  mul source (fun i=>2^arity i.1)
    (fun i=>copies i.1.h*(NativeBarrierCode.repunit (arity i.1)+64^arity i.1*NativeBarrierCode.repunit (arity i.1)))
    slots_file
    (mul source (fun i=>copies i.1.h)
      (fun i=>NativeBarrierCode.repunit (arity i.1)+64^arity i.1*NativeBarrierCode.repunit (arity i.1))
      copies_file first_base_file)

theorem width_file:Prints source (fun i=>tally (width i.1.h)):=by
  have input:Prints source (fun i=>tally (i.1.h+2)):=
    add source (fun i=>i.1.h) (fun _=>2) size_file (constant source (tally 2))
  have lg:=logarithm_from source (fun i=>i.1.h+2) (fun i=>show 0< i.1.h+2 from by omega) input
  exact add source (fun i=>2*Nat.clog 2 (i.1.h+2)) (fun _=>1)
    (scale source 2 (fun i=>Nat.clog 2 (i.1.h+2)) lg) (constant source (tally 1))

theorem context_file:Prints Query.source (fun q=>source q.input):=
  fst_ (fun q:Query=>source q.input) (fun q=>tally q.index.val)

theorem inherited {out:Input_→Word} (printed:Prints source out):
    Prints Query.source (fun q=>out q.input):=
  context_file.then_ (printed.reindex Query.input)

theorem index_file:Prints Query.source (fun q=>tally q.index.val):=
  snd_ (fun q:Query=>source q.input) (fun q=>tally q.index.val)

theorem parameter_file (j:Fin 7):Prints Query.source (fun q=>tally (q.params j)):=by
  fin_cases j
  · exact inherited size_file
  · exact inherited labels_file
  · exact inherited slots_file
  · exact inherited copies_file
  · exact inherited start_file
  · exact index_file
  · exact inherited width_file

theorem query_file:Prints Query.source Query.raw:=
  frame Query.source (by decide:7≤252) Query.params (fun q=>NativeBarrierSource.switches q.bits)
    parameter_file (inherited switches_file)

end Paper7.NativeBarrierCompact.Parameters
#print axioms Paper7.NativeBarrierCompact.Parameters.query_file
