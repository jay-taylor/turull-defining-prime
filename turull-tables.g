#############################################################################
##
##  turull-tables.g
##
##  Turull's conjecture at p = 3 for G = 2G2(3) = L_2(8).3 and G = G2(3).
##  All character tables and class fusions are computed from the groups.
##
##  Usage:   gap -q turull-tables.g < /dev/null
##
##  Let U be a Sylow 3-subgroup of G and B = N_G(U) = U:T, where T is an
##  elementary abelian 2-group.  We have |B| = 54 = 3^3*2 when G = 2G2(3) and
##  |B| = 2916 = 3^6*2^2 when G = G2(3).
##
##  The quotient U/[U,U] is elementary abelian, of order 3^2 when G = 2G2(3)
##  and 3^3 when G = G2(3).  So U has 9, resp. 27, linear characters lambda,
##  and all of them satisfy lambda^3 = 1.
##
##  Claim: if chi in Irr(G) and lambda in Irr(U) is a linear character with
##  [Res_U(chi), lambda] = 1 then [chi] = 0 in Br(Q_3(chi)) if either
##
##  (W1) Q(lambda) <= Q(chi).  This holds if lambda = 1, or if Q(chi) contains
##       sqrt(-3), as lambda^3 = 1.  Then [chi] = [lambda] = 0.
##  (W2) lambda <> 1 and Ind_U^B(lambda) is real valued.  Then lambda and
##       lambda^-1 are B-conjugate, so are conjugate under an involution t in
##       T.  Now U<t>/Ker(lambda) = S_3, and Ind_U^{U<t>}(lambda) is afforded
##       by a rational representation and has multiplicity 1 in chi.
##
##  The same applies with B in place of G.
##
##  GAP may order Irr(G), Irr(B) and Irr(U) differently between runs, so the
##  output only uses data that does not depend on these orderings.
##
#############################################################################
SizeScreen( [ 100, 24 ] );;

Check := function( cond, msg )
  if cond <> true then
    Error( "CHECK FAILED: ", msg );
  fi;
  Print( "  [ok] ", msg, "\n" );
end;

##  If n = 3^a*m, with m coprime to 3, then Gal(Q_3(zeta_n)/Q_3) is the
##  product (Z/3^aZ)^* x <F> of its ramified and unramified parts, where F is
##  the Frobenius of Q_3(zeta_m), extended to fix zeta_{3^a}. Its image in
##  Gal(Q(zeta_n)/Q) = (Z/nZ)^* consists of those k that are a power of 3
##  modulo m.
LocalGalois := function( n )
  local m, pow, x;
  m := n;
  while m mod 3 = 0 do
    m := m/3;
  od;

  pow := [ 1 mod m ];
  x := 3 mod m;
  while not x in pow do
    Add( pow, x );
    x := 3*x mod m;
  od;

  return Filtered( [ 1 .. n ], k -> Gcd( k, n ) = 1 and k mod m in pow );
end;

##  The stabiliser of chi in gal. For gal = LocalGalois( n ), with the values
##  of chi in Q(zeta_n), this is Gal(Q_3(zeta_n)/Q_3(chi)), so it determines
##  Q_3(chi).
GaloisStab := function( chi, gal )
  return Filtered( gal, k -> ForAll( chi, v -> GaloisCyc( v, k ) = v ) );
end;

##  Verifies the conjecture for the group G, where name is used for printing.
Verify := function( name, G )
  local U, B, tG, tB, tU, pG, pB, lin, ind, deg, i, gal, witness, field, chi, w,
        rows, row;

  U := SylowSubgroup( G, 3 );
  B := Normalizer( G, U );
  Print( "\nG = ", name, ", |G| = ", Size( G ), ", |B| = ", Size( B ),
         ", |U| = ", Size( U ), "\n" );
  Check( IsElementaryAbelian( B/U ) and Size( B )/Size( U ) mod 2 = 0,
         "B/U is an elementary abelian 2-group" );
  Check( IsElementaryAbelian( U/DerivedSubgroup( U ) ),
         Concatenation( "U/[U,U] is elementary abelian of order ",
                        String( Index( U, DerivedSubgroup( U ) ) ) ) );

  tG := CharacterTable( G );
  tB := CharacterTable( B );
  tU := CharacterTable( U );
  pG := Filtered( Irr( tG ), x -> x[1] mod 3 <> 0 );
  pB := Filtered( Irr( tB ), x -> x[1] mod 3 <> 0 );

  # one linear character lambda of U from each B-orbit, and Ind_U^B(lambda)
  lin := [];
  ind := [];
  for chi in Filtered( Irr( tU ), x -> x[1] = 1 ) do
    i := InducedClassFunction( chi, tB );
    if not i in ind then
      Add( lin, chi );
      Add( ind, i );
    fi;
  od;

  # the degrees of the irreducible constituents of each Ind_U^B(lambda)
  deg := List( ind, x -> SortedList( List( ConstituentsOfCharacter( x ), y -> y[1] ) ) );

  # returns the smallest pair [ type, degrees ] given by a witness lambda for
  # chi, or fail if there is no witness
  witness := function( chi )
    local r, F, i, found;
    found := [];
    r := RestrictedClassFunction( chi, tU );
    F := Field( Rationals, Set( chi ) );
    for i in [ 1 .. Length( lin ) ] do
      if ScalarProduct( tU, r, lin[i] ) = 1 then
        if lin[i] = TrivialCharacter( tU ) or E(3) in F then
          Add( found, [ "W1", deg[i] ] );
        elif ind[i] = ComplexConjugate( ind[i] ) then
          Add( found, [ "W2", deg[i] ] );
        fi;
      fi;
    od;
    if found = [] then
      return fail;
    fi;
    return Minimum( found );
  end;

  gal := LocalGalois( Exponent( G ) );
  field := function( chi )
    if GaloisStab( chi, gal ) = gal then
      return "Q_3";
    fi;

    if GaloisStab( chi, gal ) = Filtered( gal, k -> k mod 3 = 1 ) then
      return "Q_3(sqrt(-3))";
    fi;

    Error( "CHECK FAILED: unexpected field" );
  end;

  rows := [];
  for chi in pG do
    w := witness( chi );
    if w = fail then
      Error( "CHECK FAILED: no witness" );
    fi;
    Add( rows, [ chi[1], field( chi ), w[1], w[2] ] );
  od;
  Sort( rows );

  Print( "   chi(1)  Q_3(chi)       type  degrees of constituents of Ind_U^B(lambda)\n" );
  for row in rows do
    Print( "   ", String( row[1], -8 ), String( row[2], -15 ), row[3], "    ",
           row[4], "\n" );
  od;
  Print( "  [ok] [chi] = 0 for all ", Length( pG ), " characters in Irr_3'(G)\n" );
  Check( ForAll( pB, x -> witness( x ) <> fail ),
         Concatenation( "[psi] = 0 for all ", String( Length( pB ) ),
                        " characters in Irr_3'(B)" ) );

  Print( "  fields:  G ", Collected( List( pG, field ) ),
         "\n           B ", Collected( List( pB, field ) ), "\n" );
  Check( Collected( List( pG, field ) ) = Collected( List( pB, field ) ),
         "the fields Q_3(chi) and Q_3(psi) agree as multisets" );
  Print( "Turull's conjecture holds for ", name, " at p = 3.\n\n" );
end;

Print( "GAP ", GAPInfo.Version, "\n" );

##  2G2(3) = L_2(8).3 is the unique primitive group of degree 28 and order 1512.
ree := AllPrimitiveGroups( DegreeOperation, 28, Size, 1512 );;
Check( Length( ree ) = 1 and StructureDescription( ree[1] ) = "PSL(2,8) : C3",
       "2G2(3) constructed as a primitive group of degree 28" );
Verify( "2G2(3)", ree[1] );

##  G2(3) as a permutation group of degree 351.
g2 := SimpleGroup( "G2(3)" );;
Check( IsomorphismTypeInfoFiniteSimpleGroup( g2 ).shortname = "G2(3)",
       "G2(3) constructed as a simple permutation group" );
Verify( "G2(3)", g2 );
