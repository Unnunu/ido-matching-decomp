#include "common.h"

#ifdef IDO_71
char* ident =
    "$Header: /hosts/bonnie/proj/irix6.4-ssg/isms/cmplrs/targucode/cfe/RCS/debug.c,v 1.1 1992/07/29 18:44:10 wsj Exp $";
#else
char* ident = "$Header: /proj/irix5.3/isms/cmplrs/cfe/RCS/debug.c,v 1.1 1992/07/29 18:44:10 wsj Exp $";
#endif

FILE* dbgout = stderr; // not sure if it's correct value